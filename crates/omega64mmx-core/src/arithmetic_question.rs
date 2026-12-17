//! Receiver-side addition and subtraction columns, in increasing bit order.

use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Operation {
    Add,
    Sub,
}

#[derive(Clone, Copy)]
pub struct Column {
    pub left: bool,
    pub right: bool,
    pub incoming: bool,
    pub result: bool,
    pub outgoing: bool,
}

impl Column {
    /// The slot selected by the claimed result bit and, for the sound
    /// theorem, by the outgoing carry or borrow.
    #[cfg_attr(verus_keep_ghost, verus_spec(slot =>
        ensures slot == if witness { self.result as int }
            else { 2 * (self.result as int) + (self.outgoing as int) },
            slot < if witness { 2usize } else { 4usize },
    ))]
    pub fn selected_slot(&self, witness: bool) -> usize {
        if witness {
            self.result as usize
        } else {
            2 * (self.result as usize) + (self.outgoing as usize)
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn bit_at(word: u64, index: usize) -> bool {
    (word >> index) & 1 == 1
}

pub open spec fn value(left: bool, right: bool, incoming: bool, op: Operation) -> int {
    match op {
        Operation::Add => (left as int) + (right as int) + (incoming as int),
        Operation::Sub => (left as int) - (right as int) - (incoming as int),
    }
}

pub open spec fn equation(c: Column, op: Operation) -> bool {
    value(c.left, c.right, c.incoming, op) == match op {
        Operation::Add => (c.result as int) + 2 * (c.outgoing as int),
        Operation::Sub => (c.result as int) - 2 * (c.outgoing as int),
    }
}

pub open spec fn connected(
    columns: Seq<Column>, left: u64, right: u64, expected: u64, op: Operation, index: int,
) -> bool {
    let column = columns[index];
    &&& column.left == bit_at(left, index as usize)
    &&& column.right == bit_at(right, index as usize)
    &&& column.result == bit_at(expected, index as usize)
    &&& column.incoming == (if index == 0 { false } else { columns[index - 1].outgoing })
    &&& equation(column, op)
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(c =>
    ensures c.left == left, c.right == right, c.incoming == incoming, equation(c, op),
))]
fn column(op: Operation, left: bool, right: bool, incoming: bool) -> Column {
    let result = left ^ right ^ incoming;
    let outgoing = match op {
        Operation::Add => (left && right) || ((left || right) && incoming),
        Operation::Sub => (!left && (right || incoming)) || (right && incoming),
    };
    Column { left, right, incoming, result, outgoing }
}

/// Return the complete column chain if every result bit agrees with the
/// independently selected word. The final column carries the overflow flag.
#[cfg_attr(verus_keep_ghost, verus_spec(trace =>
    ensures trace.is_some() ==> ({
        let columns = trace.unwrap()@;
        &&& columns.len() == 64
        &&& forall |j: int| 0 <= j < 64 ==> #[trigger]
            connected(columns, left, right, expected, op, j)
    }),
))]
pub fn columns(op: Operation, left: u64, right: u64, expected: u64) -> Option<Vec<Column>> {
    let mut columns: Vec<Column> = Vec::new();
    let mut incoming = false;
    let mut index = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant index <= 64, columns.len() == index,
            incoming == (if index == 0 { false } else { columns@[index as int - 1].outgoing }),
            forall |j: int| 0 <= j < index ==> #[trigger]
                connected(columns@, left, right, expected, op, j),
        decreases 64 - index,
    ))]
    while index < 64 {
        let c = column(op, (left >> index) & 1 == 1, (right >> index) & 1 == 1, incoming);
        if c.result != ((expected >> index) & 1 == 1) {
            return None;
        }
        incoming = c.outgoing;
        #[cfg(verus_keep_ghost)]
        vstd::prelude::proof_decl! { let ghost before = columns@; }
        columns.push(c);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall |j: int| 0 <= j <= index implies #[trigger]
                connected(columns@, left, right, expected, op, j) by {
                if j < index {
                    assert(connected(before, left, right, expected, op, j));
                }
            }
        }
        index += 1;
    }
    Some(columns)
}

#[derive(Clone, Copy)]
pub enum Operand {
    Literal(u64),
    Prior(u64),
}

impl Operand {
    /// Keep the ordinal in a reference slot, even when its value is zero.
    #[cfg_attr(verus_keep_ghost, verus_spec(out =>
        ensures out == match self {
            Operand::Literal(word) => (false, word),
            Operand::Prior(row) => (true, row),
        },
    ))]
    pub fn raw(self) -> (bool, u64) {
        match self {
            Operand::Literal(word) => (false, word),
            Operand::Prior(row) => (true, row),
        }
    }
}

#[derive(Clone, Copy)]
pub enum GraphOp {
    Plus,
    Minus,
    Neg,
}

pub struct Evaluated {
    pub operation: Operation,
    pub left: u64,
    pub right: u64,
    pub result: u64,
}

#[cfg(verus_keep_ghost)]
verus! {

pub open spec fn operand_value(operand: Operand, prior: Seq<u64>) -> Option<u64> {
    match operand {
        Operand::Literal(word) => Some(word),
        Operand::Prior(row) => if row < prior.len() { Some(prior[row as int]) } else { None },
    }
}

pub open spec fn graph_value(
    op: GraphOp, x: Operand, y: Operand, prior: Seq<u64>,
) -> Option<(Operation, u64, u64)> {
    match (operand_value(x, prior), operand_value(y, prior)) {
        (Some(x_value), Some(y_value)) => match op {
            GraphOp::Plus => Some((Operation::Add, x_value, y_value)),
            GraphOp::Minus => Some((Operation::Sub, x_value, y_value)),
            GraphOp::Neg => if matches!(y, Operand::Literal(0)) {
                Some((Operation::Sub, 0, x_value))
            } else {
                None
            },
        },
        _ => None,
    }
}

} // verus!

#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out == operand_value(operand, prior@),
))]
fn resolve(operand: Operand, prior: &[u64]) -> Option<u64> {
    match operand {
        Operand::Literal(word) => Some(word),
        Operand::Prior(row) if row < prior.len() as u64 => Some(prior[row as usize]),
        Operand::Prior(_) => None,
    }
}

/// Resolve only already consumed rows and compute the wrapping result.
#[cfg_attr(verus_keep_ghost, verus_spec(out =>
    ensures out.is_some() == graph_value(op, x, y, prior@).is_some(),
        out.is_some() ==> {
            let value = out.unwrap();
            &&& graph_value(op, x, y, prior@) == Some((value.operation, value.left, value.right))
            &&& value.result as int == match value.operation {
                Operation::Add => (value.left as int + value.right as int) % 0x10000000000000000int,
                Operation::Sub => (value.left as int - value.right as int) % 0x10000000000000000int,
            }
        },
))]
pub fn evaluate(op: GraphOp, x: Operand, y: Operand, prior: &[u64]) -> Option<Evaluated> {
    let x_value = resolve(x, prior)?;
    let y_value = resolve(y, prior)?;
    let (operation, left, right) = match op {
        GraphOp::Plus => (Operation::Add, x_value, y_value),
        GraphOp::Minus => (Operation::Sub, x_value, y_value),
        GraphOp::Neg if matches!(y, Operand::Literal(0)) => (Operation::Sub, 0, x_value),
        GraphOp::Neg => return None,
    };
    let result = match operation {
        Operation::Add => left.wrapping_add(right),
        Operation::Sub => left.wrapping_sub(right),
    };
    Some(Evaluated { operation, left, right, result })
}

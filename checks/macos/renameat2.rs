//! Host ABI bridge for unchanged Linux-targeted bootstrap compiler source.
//! Only the exact compiler call (-100,old,-100,new,RENAME_NOREPLACE=1) is supported.
use std::ffi::{c_char,c_int};
unsafe extern "C" {
    fn renameatx_np(from:c_int,old:*const c_char,to:c_int,new:*const c_char,flags:u32)->c_int;
    fn __error()->*mut c_int;
}
#[unsafe(no_mangle)]
// verus-boundary dc5f7f04cceab82ded278b0aa0df3e189d51e4e07d782b7a13ed47b2e6667edc Translates the compiler's exact Linux no-replace rename call to Darwin's atomic no-replace filesystem API; the host syscall is the trust boundary.
pub unsafe extern "C" fn renameat2(fd:c_int,old:*const c_char,to:c_int,new:*const c_char,flags:u32)->c_int {
    if fd != -100 || to != -100 || flags != 1 || old.is_null() || new.is_null() {
        unsafe {*__error()=22;}
        return -1;
    }
    // Darwin AT_FDCWD=-2, RENAME_EXCL=4: atomic rename failing if target exists.
    unsafe {renameatx_np(-2,old,-2,new,4)}
}
#[cfg(test)]
mod tests {
    use super::*;
    use std::{ffi::CString,fs,path::PathBuf};
    fn invoke(from:&PathBuf,to:&PathBuf)->i32 {
        let a=CString::new(from.to_str().unwrap()).unwrap();
        let b=CString::new(to.to_str().unwrap()).unwrap();
        unsafe {renameat2(-100,a.as_ptr(),-100,b.as_ptr(),1)}
    }
    #[test]
    fn no_replace_directories_and_invalid_flags() {
        let root=std::env::current_dir().unwrap().join(format!("target/renameat2-trial-{}",std::process::id()));
        fs::create_dir(&root).unwrap();
        let a=root.join("source");let b=root.join("destination");
        fs::create_dir(&a).unwrap();fs::write(a.join("payload"),b"preserve").unwrap();
        assert_eq!(invoke(&a,&b),0);assert!(!a.exists());assert_eq!(fs::read(b.join("payload")).unwrap(),b"preserve");
        fs::create_dir(&a).unwrap();fs::write(a.join("payload"),b"new").unwrap();
        assert_eq!(invoke(&a,&b),-1);
        assert_eq!(std::io::Error::last_os_error().raw_os_error(),Some(17));
        assert_eq!(fs::read(a.join("payload")).unwrap(),b"new");assert_eq!(fs::read(b.join("payload")).unwrap(),b"preserve");
        let x=CString::new(a.to_str().unwrap()).unwrap();let y=CString::new(b.to_str().unwrap()).unwrap();
        assert_eq!(unsafe {renameat2(-100,x.as_ptr(),-100,y.as_ptr(),2)},-1);
        assert_eq!(std::io::Error::last_os_error().raw_os_error(),Some(22));
        fs::remove_dir_all(root).unwrap();
    }
}

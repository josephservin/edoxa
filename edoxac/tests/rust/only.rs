//! A Rust program without the standard library and without the runtime of Edoxa that
//! asks rules compiled from tests/rust/only.edoxa
#![no_std]
#![no_main]
#[path = "../../build/tests/rust/only.edoxa.rs"]
mod edoxa;

unsafe extern "C" {
    fn putchar(c: i32) -> i32;
}
fn put(n: i64) {
    unsafe { putchar(b'0' as i32 + n as i32) };
}
fn seen(n: i64, d: i64) {
    put(n - 10);
    put(d);
}
#[unsafe(no_mangle)]
pub extern "C" fn main() -> i32 {
    edoxa::start();
    for r in 0..4 {
        for a in 0..4 {
            put(edoxa::decide(r, a));
        }
    }
    let asked = (edoxa::quiet(12), edoxa::quiet(3));
    unsafe { putchar(b'\n' as i32) };
    (asked != (true, false) || edoxa::twice(1.25) != 2.5) as i32
}
#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

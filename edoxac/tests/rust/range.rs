pub fn low(a: u8) -> u8 {
    a
}
pub fn far() -> u64 {
    u64::MAX
}
pub fn lists(_l: &[i64]) -> i64 {
    0
}
fn hidden() -> i64 {
    0
}
pub fn status() -> Result<(), i32> {
    Err(hidden() as i32)
}

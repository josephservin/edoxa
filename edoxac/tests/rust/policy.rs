//! What tests/rust/both.edoxa calls, and what calls it back.
use crate::edoxa;

pub fn small(a: u8, b: i32) -> u32 {
    a as u32 + b as u32
}
pub fn half(x: f64) -> f64 {
    x / 2.0
}
pub fn single(x: f64) -> f32 {
    x as f32
}
pub fn note(_role: u32, _act: u32, _allowed: bool) {}
pub fn even(n: i64) -> bool {
    n % 2 == 0
}
pub fn root(n: u64) -> Option<u64> {
    let r = n.isqrt();
    (r * r == n).then_some(r)
}
pub fn divide(a: i64, b: i64) -> Option<(i64, i64)> {
    Some((a.checked_div(b)?, a.checked_rem(b)?))
}
pub fn limits() -> (i64, i64) {
    (i64::MIN, i64::MAX)
}
pub fn r#match() -> i64 {
    7
}
/// Asks Edoxa about every pair
pub fn allowed(roles: i64, acts: i64) -> i64 {
    let mut n = 0;
    for r in 0..roles {
        for a in 0..acts {
            n += edoxa::decide(r, a);
        }
    }
    n
}
/// Each form of an exported predicate
pub fn ask(n: i64) -> i64 {
    edoxa::quiet(n);
    let (q, r) = edoxa::split(n).unwrap_or((-1, -1));
    let t = edoxa::twice(1.5) as i64;
    let f = edoxa::factorial(n).unwrap_or(0);
    1000 * q + 100 * r + 10 * t + edoxa::is_small(n) as i64 + 10000 * f + 1000000 * edoxa::version()
        + 10000000 * edoxa::named(2).unwrap_or(0) + 100000000 * edoxa::named(3).unwrap_or(9)
}
/// Predicates that leave their last call to the caller
pub fn last(n: i64) -> i64 {
    assert!(edoxa::countdown(3) && !edoxa::countdown(0));
    assert_eq!(edoxa::down(-1, 0), None);
    assert_eq!((edoxa::above(8), edoxa::above(9), edoxa::above(25), edoxa::above(490000), edoxa::above(0)), (Some(3), Some(5), Some(700), None, None));
    assert_eq!((edoxa::half_above(9), edoxa::half_above(490000)), (Some(2.5), None));
    assert!(edoxa::say_above(9) && !edoxa::say_above(490000) && !edoxa::say_above(0));
    let h = edoxa::halves(n, 8.0).unwrap_or(-1.0);
    edoxa::down(n, 0).unwrap_or(-1) + 100 * edoxa::down(100001, 1).unwrap_or(-1) + (h * 1e9) as i64
}

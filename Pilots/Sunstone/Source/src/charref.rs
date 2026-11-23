//! Numeric character references: HTML §13.2.5.80, the numeric character reference end state.
//!
//! `&#x80;` does not mean U+0080. The standard maps a reference's number to a code point through a
//! table inherited from Windows-1252 and replaces numbers that are not characters at all. [`resolve`]
//! is that mapping, and it always returns a Unicode scalar value.

pub const REPLACEMENT: u32 = 0xFFFD;
pub const SCALAR_MAX: u32 = 0x0010_FFFF;
/// Where [`accumulate`] stops counting: any number above [`SCALAR_MAX`] resolves the same way.
pub const OVERFLOW: u32 = SCALAR_MAX + 1;

const WINDOWS_1252: [u32; 32] = [
    0x20AC, 0x0081, 0x201A, 0x0192, 0x201E, 0x2026, 0x2020, 0x2021, 0x02C6, 0x2030, 0x0160, 0x2039, 0x0152, 0x008D, 0x017D, 0x008F, 0x0090,
    0x2018, 0x2019, 0x201C, 0x201D, 0x2022, 0x2013, 0x2014, 0x02DC, 0x2122, 0x0161, 0x203A, 0x0153, 0x009D, 0x017E, 0x0178,
];

/// Appends one digit to a reference's number. The result saturates at [`OVERFLOW`], so a long run of
/// digits cannot wrap back into the range of real characters. `radix` is 10 or 16 and `digit` is below it.
#[inline(always)]
pub fn accumulate(number: u32, radix: u32, digit: u32) -> u32 {
    if number >= OVERFLOW || radix > 16 || digit >= 16 {
        return OVERFLOW;
    }
    let next = number * radix + digit;
    if next > OVERFLOW { OVERFLOW } else { next }
}

/// The code point a reference's number stands for.
#[inline(always)]
pub fn resolve(number: u32) -> u32 {
    if number == 0 || number > SCALAR_MAX || (number >= 0xD800 && number <= 0xDFFF) {
        REPLACEMENT
    } else if number >= 0x80 && number <= 0x9F {
        WINDOWS_1252[(number - 0x80) as usize]
    } else {
        number
    }
}

// The two classes below are helpers that return `bool`: a local `let class = a || b` translates to a
// Lean binding whose type the elaborator cannot infer; a function's declared result type settles it.

#[inline(always)]
fn is_noncharacter(number: u32) -> bool {
    (number >= 0xFDD0 && number <= 0xFDEF) || (number & 0xFFFE) == 0xFFFE
}

#[inline(always)]
fn is_control(number: u32) -> bool {
    (number < 0x20 && number != 0x09 && number != 0x0A && number != 0x0C) || (number >= 0x7F && number <= 0x9F)
}

/// Whether the standard reports a parse error for this number. The tree is the same either way.
#[inline(always)]
pub fn is_error(number: u32) -> bool {
    number == 0 || number > SCALAR_MAX || (number >= 0xD800 && number <= 0xDFFF) || is_noncharacter(number) || is_control(number)
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;

    #[test]
    fn every_number_resolves_to_a_scalar_value() {
        for number in (0..=0x0011_0400).chain([u32::MAX - 1, u32::MAX]) {
            assert!(char::from_u32(resolve(number)).is_some(), "{number:#x}");
        }
    }

    #[test]
    fn replacements_follow_the_standard() {
        assert_eq!(resolve(0), REPLACEMENT);
        assert_eq!(resolve(0xD800), REPLACEMENT);
        assert_eq!(resolve(0x0011_0000), REPLACEMENT);
        assert_eq!(resolve(0x80), 0x20AC);
        assert_eq!(resolve(0x81), 0x81);
        assert_eq!(resolve(0x99), 0x2122);
        assert_eq!(resolve(0x9F), 0x0178);
        assert_eq!(resolve(0x41), 0x41);
        assert_eq!(resolve(0x0D), 0x0D);
        assert!(is_error(0x0D) && is_error(0x80) && is_error(0xFFFE) && is_error(0x0001_FFFF) && !is_error(0x0A) && !is_error(0x41));
    }

    #[test]
    fn accumulation_saturates() {
        let mut decimal = 0;
        for digit in [1, 2, 3, 4] {
            decimal = accumulate(decimal, 10, digit);
        }
        assert_eq!(decimal, 1234);
        let mut hex = 0;
        for _ in 0..40 {
            hex = accumulate(hex, 16, 15);
        }
        assert_eq!(hex, OVERFLOW);
        assert_eq!(accumulate(SCALAR_MAX, 16, 0), OVERFLOW);
        assert_eq!(accumulate(0x0001_0FFF, 16, 0xF), SCALAR_MAX);
    }
}

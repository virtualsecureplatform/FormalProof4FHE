// The audit appends the pinned check_folded body and the three extracted roots.
use algebra::{Field, Goldilocks, NTTField, transformation::AbstractNTT};

struct Shape {
    width: usize,
    polynomial_size: usize,
}

type Error = String;
fn error(message: &str) -> Error {
    message.into()
}
fn convert(error: impl std::fmt::Display) -> Error {
    error.to_string()
}

const P: u128 = 0xffff_ffff_0000_0001;

fn evaluate(coeffs: &[u64], root: u64, index: usize) -> u64 {
    let reversed = index.reverse_bits() >> (usize::BITS - coeffs.len().ilog2());
    let mut exponent = 2 * reversed + 1;
    let mut node = 1u128;
    let mut power = u128::from(root);
    while exponent > 0 {
        if exponent & 1 == 1 {
            node = node * power % P;
        }
        power = power * power % P;
        exponent >>= 1;
    }
    coeffs
        .iter()
        .rev()
        .fold(0u128, |acc, &word| (acc * node + u128::from(word)) % P) as u64
}

fn check_word_view(length: usize, start: usize) {
    let raw: Vec<_> = (0..start + length + 1)
        .map(|i| match i % 5 {
            0 => 0,
            1 => P as u64 - 1,
            2 => P as u64,
            3 => u64::MAX,
            _ => (i as u64).wrapping_mul(0x9e3779b97f4a7c15),
        })
        .collect();
    let mut storage: Vec<_> = raw.iter().copied().map(Goldilocks::new).collect();
    let slice = &mut storage[start..start + length];
    let base = slice.as_ptr().cast::<u64>();
    let words = normalized_view(slice);
    assert_eq!(words.len(), length);
    assert_eq!(words.as_ptr(), base);
    for (i, word) in words.iter_mut().enumerate() {
        assert_eq!(*word, (u128::from(raw[start + i]) % P) as u64);
        *word = i as u64 + 11;
    }
    for (i, field) in storage.iter().enumerate() {
        if (start..start + length).contains(&i) {
            assert!(field.is_canonical());
            assert_eq!(field.value(), (i - start) as u64 + 11);
        } else {
            assert_eq!(field.is_canonical(), u128::from(raw[i]) < P);
            assert_eq!(field.value(), (u128::from(raw[i]) % P) as u64);
        }
    }
}

fn main() {
    for start in 0..8 {
        for length in [0, 1, 32, 512, 1024] {
            check_word_view(length, start);
        }
    }
    for (n, root) in DOMAINS {
        let shape = Shape {
            width: 2,
            polynomial_size: n,
        };
        let dense: Vec<u64> = (0..n)
            .map(|i| match i % 4 {
                0 => u64::MAX,
                1 => P as u64,
                _ => (i as u64).wrapping_mul(0x9e3779b97f4a7c15),
            })
            .collect();
        let coefficients = vec![
            dense.iter().copied().map(Goldilocks::new).collect(),
            vec![Goldilocks::new(P as u64); n],
        ];
        let mut claims = vec![
            (0..n)
                .map(|i| Goldilocks::new(evaluate(&dense, root, i)))
                .collect(),
            vec![Goldilocks::new(P as u64); n],
        ];
        let check = |a: &[Vec<Goldilocks>], b: &[Vec<Goldilocks>]| check_folded(&shape, a, b);
        assert!(check(&coefficients, &claims).is_ok());
        for row in 0..shape.width {
            for i in 0..n {
                let original = claims[row][i];
                claims[row][i] = Goldilocks::new(original.value() + 1);
                assert_eq!(
                    check(&coefficients, &claims).unwrap_err(),
                    "folded NTT identity failed"
                );
                claims[row][i] = original;
            }
            for delta in [-1isize, 1] {
                let mut malformed = claims.clone();
                malformed[row].resize(n.checked_add_signed(delta).unwrap(), Goldilocks::new(0));
                assert_eq!(
                    check(&coefficients, &malformed).unwrap_err(),
                    "malformed folded polynomial dimensions"
                );
                assert_eq!(
                    check(&malformed, &claims).unwrap_err(),
                    "malformed folded polynomial dimensions"
                );
            }
        }
        assert!(check(&coefficients[..1], &claims).is_err());
        assert!(check(&coefficients, &claims[..1]).is_err());
    }
}

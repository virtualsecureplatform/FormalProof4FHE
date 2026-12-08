// Differential check for the Goldilocks transform sizes in the calibrated PCS.
use concrete_ntt::prime64::Plan;

const P: u64 = 0xffff_ffff_0000_0001;

fn multiply(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % P as u128) as u64
}

fn power(mut base: u64, mut exponent: usize) -> u64 {
    let mut out = 1;
    while exponent != 0 {
        if exponent & 1 == 1 {
            out = multiply(out, base);
        }
        base = multiply(base, base);
        exponent >>= 1;
    }
    out
}

fn main() {
    for height in [5, 9, 10] {
        let size = 1usize << height;
        let plan = Plan::try_new(size, P).unwrap();
        let root = plan.root();
        // NativeNTTRoots.goldilocksRoot uses this checked order-2^32 root.
        let modeled_root = power(1753635133440165772, 1usize << (31 - height));
        assert_eq!(root, modeled_root, "plan root at height {height}");
        assert_eq!(power(root, size), P - 1);
        let nodes: Vec<_> = (0..size)
            .map(|i| power(root, 2 * (i.reverse_bits() >> (usize::BITS - height)) + 1))
            .collect();
        let mut expected = vec![1; size];
        let mut actual = vec![0; size];
        for degree in 0..size {
            actual.fill(0);
            actual[degree] = 1;
            plan.fwd(&mut actual);
            for (i, (&word, value)) in actual.iter().zip(expected.iter_mut()).enumerate() {
                assert_eq!(word, *value, "height {height}, degree {degree}, output {i}");
                *value = multiply(*value, nodes[i]);
            }
        }
        println!("Verified {} basis outputs for size {size}", size * size);
    }
}

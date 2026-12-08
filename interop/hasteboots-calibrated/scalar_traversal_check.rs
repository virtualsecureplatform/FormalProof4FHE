// The extraction audit supplies traverse from the pinned scalar Rust source.
fn main() {
    for log in 0..=10 {
        let n = 1usize << log;
        let mut data = vec![0u64; n];
        let base = data.as_ptr() as usize;
        let twiddles: Vec<u64> = (0..n as u64).collect();
        let mut visits = Vec::new();
        traverse(&mut data, &twiddles, 0, 0, |left, right, weight| {
            visits.push((
                left as *mut u64 as usize,
                right as *mut u64 as usize,
                weight,
            ));
        });

        let mut actual = visits.into_iter();
        for stage in 0..log {
            let groups = 1usize << stage;
            let half = n / (2 * groups);
            for group in 0..groups {
                for lane in 0..half {
                    let left = group * (2 * half) + lane;
                    let address = |i: usize| base + std::mem::size_of::<u64>() * i;
                    assert_eq!(
                        actual.next(),
                        Some((address(left), address(left + half), (groups + group) as u64)),
                        "n={n} stage={stage} group={group} lane={lane}"
                    );
                }
            }
        }
        assert!(actual.next().is_none(), "extra callback for n={n}");
    }
}

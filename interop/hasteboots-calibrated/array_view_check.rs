// The extraction audit supplies the two array constructors from locked pulp.
fn check<const WIDTH: usize>(length: usize, start: usize) {
    let mut storage: Vec<u64> = (0..(length + start + 1) as u64).collect();
    let slice = &mut storage[start..start + length];
    let base = slice.as_ptr();
    let verify = |word: &u64, index: usize| {
        assert_eq!(word as *const u64, base.wrapping_add(index));
        assert_eq!(*word, (start + index) as u64);
    };
    let vector_count = length / WIDTH;
    let block_count = vector_count / 2;
    let (vectors, tail) = as_arrays::<WIDTH, _>(slice);
    let (blocks, last) = as_arrays::<2, _>(vectors);
    assert_eq!(
        (blocks.len(), last.len(), tail.len()),
        (block_count, vector_count % 2, length % WIDTH)
    );
    for (block, pair) in blocks.iter().enumerate() {
        for (side, vector) in pair.iter().enumerate() {
            for (lane, word) in vector.iter().enumerate() {
                verify(word, (2 * block + side) * WIDTH + lane);
            }
        }
    }
    for (i, word) in last.iter().flatten().enumerate() {
        verify(word, 2 * block_count * WIDTH + i);
    }
    for (i, word) in tail.iter().enumerate() {
        verify(word, vector_count * WIDTH + i);
    }

    let (vectors, tail) = as_arrays_mut::<WIDTH, _>(slice);
    let (blocks, last) = as_arrays_mut::<2, _>(vectors);
    let write = |word: &mut u64, index: usize| {
        verify(word, index);
        *word = !((start + index) as u64);
    };
    for (block, pair) in blocks.iter_mut().enumerate() {
        for (side, vector) in pair.iter_mut().enumerate() {
            for (lane, word) in vector.iter_mut().enumerate() {
                write(word, (2 * block + side) * WIDTH + lane);
            }
        }
    }
    for (i, word) in last.iter_mut().flatten().enumerate() {
        write(word, 2 * block_count * WIDTH + i);
    }
    for (i, word) in tail.iter_mut().enumerate() {
        write(word, vector_count * WIDTH + i);
    }
    for (i, &word) in storage.iter().enumerate() {
        let expected = if (start..start + length).contains(&i) {
            !(i as u64)
        } else {
            i as u64
        };
        assert_eq!(
            word, expected,
            "width={WIDTH} start={start} length={length} index={i}"
        );
    }
}

fn check_visit<const LANES: usize, const WEIGHTS: usize>(
    pair: &mut [[u64; LANES]; 2], weights: &[u64; WEIGHTS], block: usize, start: usize,
) {
    for (lane, weight) in weights.iter().enumerate() {
        assert_eq!(*weight, (start + block * WEIGHTS + lane) as u64);
    }
    for (offset, word) in pair.iter_mut().flatten().enumerate() {
        assert_eq!(*word, (block * 2 * LANES + offset) as u64);
        *word = !*word;
    }
}

fn check_packed(length: usize, half: usize, traverse: fn(&mut [u64], &[u64], usize)) {
    let twiddles: Vec<_> = (0..length as u64).collect();
    let mut data = twiddles.clone();
    traverse(&mut data, &twiddles, length / (2 * half));
    for (index, word) in data.into_iter().enumerate() {
        assert_eq!(word, !(index as u64));
    }
}

fn main() {
    for log in 2..=10 {
        let length = 1 << log;
        if length >= 8 {
            check_packed(length, 2, packed_4_2);
            check_packed(length, 1, packed_4_1);
        }
        if length >= 16 {
            check_packed(length, 4, packed_8_4);
            check_packed(length, 2, packed_8_2);
            check_packed(length, 1, packed_8_1);
        }
    }
    for length in 0..=1024 {
        for start in 0..8 {
            check::<2>(length, start);
            check::<4>(length, start);
            check::<8>(length, start);
        }
    }
}

#[path = "statement_reader.rs"]
mod statement_reader;
mod tests {
    use super::statement_reader::statement;

    fn packet(body: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for value in [body, &[0], &[0]] {
            bytes.extend_from_slice(&[251, 216, 2]);
            bytes.resize(bytes.len() + 728, 0);
            bytes.extend_from_slice(value);
        }
        bytes
    }

    #[test]
    fn serialization_check_preserves_chunk_boundaries_and_exact_eof() {
        use super::statement_reader::{match_chunk, matched_file};
        let bytes = [0, 251, 255, 7, 0];
        for split in 0..=bytes.len() {
            let pos = match_chunk(&bytes, 0, &bytes[..split]).unwrap();
            assert_eq!(pos, split);
            assert_eq!(match_chunk(&bytes, pos, &[]), Some(pos));
            assert_eq!(matched_file(&bytes, pos), split == bytes.len());
            let end = match_chunk(&bytes, pos, &bytes[split..]).unwrap();
            assert!(matched_file(&bytes, end));
        }
        for i in 0..bytes.len() {
            let mut changed = bytes;
            changed[i] ^= 1;
            assert_eq!(match_chunk(&bytes, 0, &changed), None);
        }
        assert_eq!(match_chunk(&bytes, bytes.len(), &[0]), None);
        assert_eq!(match_chunk(&bytes, usize::MAX, &[]), None);
        assert_eq!(match_chunk(&[], 0, &[]), Some(0));
        assert!(matched_file(&[], 0));
    }

    #[test]
    fn lookup_extension_requires_three_canonical_coordinates() {
        use super::statement_reader::{hadamard_end, ntts_end, proof_tail, sources_end};
        let proof = include_bytes!("public-vector/challenge-proof.bin");
        let hadamard = sources_end(proof, 65).unwrap();
        let ntt = hadamard_end(proof, hadamard).unwrap();
        let radix = ntts_end(proof, ntt).unwrap();
        assert_eq!(proof[radix], 2);
        // Prepend a radix proof with a single extension in its lookup helper vector.
        for (extension, expected) in [
            (&[3, 0, 1, 2][..], true),
            (&[2, 0, 1], false),
            (&[4, 0, 1, 2, 3], false),
            (&[3, 0, 251, 1, 0, 2], false),
        ] {
            let mut tail = vec![3, 0, 0, 0, 0, 0, 0, 0, 1];
            tail.extend_from_slice(extension);
            tail.extend_from_slice(&[0, 0]);
            tail.extend_from_slice(&proof[radix + 1..]);
            assert_eq!(proof_tail(&tail, 0), expected);
        }
    }

    #[test]
    fn complete_suffix_requires_exact_eof() {
        use super::statement_reader::{hadamard_end, ntts_end, proof_tail, sources_end};
        for proof in [
            include_bytes!("public-vector/challenge-proof.bin").as_slice(),
            include_bytes!("public-vector/opening-proof.bin").as_slice(),
        ] {
            let relation = sources_end(proof, 65).unwrap();
            let transforms = hadamard_end(proof, relation).unwrap();
            let radix = ntts_end(proof, transforms).unwrap();
            let profile: [u8; 64] = proof[..64].try_into().unwrap();
            assert_eq!(
                super::statement_reader::proof(proof, &profile, 12),
                Some((relation, transforms, radix))
            );
            assert!(proof_tail(proof, radix));
            for end in radix..proof.len() {
                assert!(!proof_tail(&proof[..end], radix));
            }
            let mut extra = proof.to_vec();
            extra.push(0);
            assert!(!proof_tail(&extra, radix));
        }
    }

    #[test]
    fn ntt_scan_uses_nested_batch_evaluations() {
        use super::statement_reader::ntts_end;
        let mut proof = vec![1, 1, 1, 8, 1, 1, 9]; // one NTT with two matrices
        for _ in 0..2 {
            proof.extend_from_slice(&[1, 10, 2, 1, 11, 2, 12, 13, 1, 1, 14, 1]);
            proof.extend(0..64);
        }
        for len in 0..proof.len() {
            assert_eq!(ntts_end(&proof[..len], 0), None);
        }
        let end = proof.len();
        proof.push(253);
        assert_eq!(ntts_end(&proof, 0), Some(end));
        assert_eq!(ntts_end(&[0, 254], 0), Some(1));
    }

    #[test]
    fn hadamard_scan_checks_nested_counts_words_and_digest_paths() {
        use super::statement_reader::hadamard_end;
        // Three matrices, each with one one-word row. Follow with one opening.
        let mut bytes = vec![1, 1, 250, 1, 1, 0, 1, 1, 42];
        bytes.extend_from_slice(&[1, 1, 3, 1, 4]); // test and evaluation rows
        bytes.extend_from_slice(&[1, 1, 251, 0, 1, 1]); // one column, value 256, one digest
        bytes.extend(0..64);
        let end = bytes.len();
        for n in 0..end {
            assert_eq!(hadamard_end(&bytes[..n], 0), None);
        }
        bytes.extend_from_slice(&[254, 255]);
        assert_eq!(hadamard_end(&bytes, 0), Some(end));
        bytes[18] = 0; // nonminimal two-byte field word
        assert_eq!(hadamard_end(&bytes, 0), None);
        assert_eq!(
            hadamard_end(&[253, 255, 255, 255, 255, 255, 255, 255, 255], 0),
            None
        );
        assert_eq!(hadamard_end(&[19, 0, 0, 0, 0, 255], 1), Some(5));
    }

    #[test]
    fn calibrated_sources_end_at_the_hadamard_field() {
        use super::statement_reader::sources_end;
        let sample = include_bytes!("public-vector/challenge-proof.bin");
        let mut pos = 65;
        for count in [17, 17, 2, 4] {
            assert_eq!(sample[pos], count);
            let mut wrong = sample.to_vec();
            wrong[pos] += 1;
            assert_eq!(sources_end(&wrong, 65), None);
            pos += 1 + usize::from(count) * 64;
            assert_eq!(sources_end(&sample[..pos - 1], 65), None);
        }
        assert_eq!(sample[pos..pos + 3], [251, 0, 8]);
        assert_eq!(sample[pos + 3..pos + 3 + 2048], [0; 2048]);
        let end = pos + 3 + 2048;
        assert_eq!(sources_end(sample, 65), Some(end));
        assert_eq!(sources_end(&sample[..end], 65), Some(end));
        assert_eq!(sources_end(&sample[..end - 1], 65), None);
        let mut wrong = sample.to_vec();
        wrong[pos + 1] ^= 1;
        assert_eq!(sources_end(&wrong, 65), None);

        let mut wide = sample[..end - 1].to_vec();
        wide.extend_from_slice(&[253, 0, 0, 0, 0, 1, 0, 0, 0]);
        wide.extend_from_slice(&sample[end..]);
        assert_eq!(sources_end(&wide, 65), Some(end + 8));
        wide[end + 4] = 0;
        assert_eq!(sources_end(&wide, 65), None);
    }

    #[test]
    fn proof_prefix_checks_every_profile_byte_and_the_canonical_version() {
        use super::statement_reader::proof_prefix;
        let sample = include_bytes!("public-vector/challenge-proof.bin");
        let id: [u8; 64] = sample[..64].try_into().unwrap();
        assert_eq!(proof_prefix(sample, &id, 12), Some(65));
        for i in 0..64 {
            let mut other = id;
            other[i] ^= 1;
            assert_eq!(proof_prefix(sample, &other, 12), None);
        }
        for len in 0..=64 {
            assert_eq!(proof_prefix(&sample[..len], &id, 12), None);
        }
        assert_eq!(proof_prefix(sample, &id, 11), None);
        for (version, encoded) in [
            (12u32, &[12][..]),
            (251, &[251, 251, 0]),
            (65536, &[252, 0, 0, 1, 0]),
            (u32::MAX, &[252, 255, 255, 255, 255]),
        ] {
            let wire = [id.as_slice(), encoded, &[41]].concat();
            assert_eq!(proof_prefix(&wire, &id, version), Some(64 + encoded.len()));
        }
        assert_eq!(
            proof_prefix(&[id.as_slice(), &[251, 12, 0]].concat(), &id, 12),
            None
        );
    }

    #[test]
    fn canonical_integer_boundaries() {
        for (value, bytes) in [
            (250, &[250][..]),
            (251, &[251, 251, 0]),
            (65535, &[251, 255, 255]),
            (65536, &[252, 0, 0, 1, 0]),
            (1 << 32, &[253, 0, 0, 0, 0, 1, 0, 0, 0]),
            (u64::MAX, &[253, 255, 255, 255, 255, 255, 255, 255, 255]),
        ] {
            let input = packet(bytes);
            assert_eq!(statement(&input).unwrap()[0].1, value);
        }
        for bad in [
            &[251, 1, 0][..],
            &[252, 255, 255, 0, 0],
            &[253, 255, 255, 255, 255, 0, 0, 0, 0],
            &[254],
            &[255],
        ] {
            assert!(statement(&packet(bad)).is_none());
        }
    }

    #[test]
    fn rejects_truncated_final_body_at_each_payload_byte() {
        for (tag, width) in [(251, 2), (252, 4), (253, 8)] {
            let mut input = packet(&[0]);
            input.pop();
            input.push(tag);
            for _ in 0..width {
                assert!(statement(&input).is_none());
                input.push(255);
            }
            assert!(statement(&input).is_some());
        }
    }

    #[test]
    fn rejects_other_mask_dimensions_in_each_ciphertext() {
        for index in 0..3 {
            for dimension in [727u16, 729] {
                let mut bytes = Vec::new();
                for i in 0..3 {
                    let n = if i == index { dimension } else { 728 };
                    bytes.push(251);
                    bytes.extend_from_slice(&n.to_le_bytes());
                    bytes.resize(bytes.len() + usize::from(n) + 1, 0);
                }
                assert!(statement(&bytes).is_none());
            }
        }
    }

    #[test]
    fn calibrated_statement_and_file_boundaries() {
        let bytes = include_bytes!("public-vector/statement.bin");
        let parsed = statement(bytes).unwrap();
        assert!(parsed.iter().all(|(mask, _)| mask.len() == 728));
        assert!(statement(&bytes[..bytes.len() - 1]).is_none());
        assert!(statement(&[bytes.as_slice(), &[0]].concat()).is_none());
    }
}

//! Calibrated two-file verifier for a trusted profile bundle and public setup.
use super::statement_reader;
use algebra::{Field, Goldilocks as F, GoldilocksExtension3 as E};
use pcs::{
    classical_profile::ProfileParameters,
    matrix_weighted::{BatchOpening, Column, Opening, Parameters},
    utils::{code::BlockReedSolomonCode, hash::Digest512},
};
use snarks::packed_pbs::{self as pbs, canonical::classical};
use std::io::{self, Write};

pub(super) type WireProof =
    classical::Proof<F, E, Opening<F, Digest512>, BatchOpening<F, Digest512>>;
type Error = Box<dyn std::error::Error>;

// Compare canonical serialization incrementally so the multi-gigabyte proof
// does not require a second serialized buffer.
struct Remaining<'a> {
    input: &'a [u8],
    pos: usize,
}

impl Write for Remaining<'_> {
    fn write(&mut self, chunk: &[u8]) -> io::Result<usize> {
        statement_reader::match_write(self.input, &mut self.pos, chunk)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "noncanonical encoding"))
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

pub(super) fn read<T: serde::de::DeserializeOwned + serde::Serialize>(
    bytes: &[u8],
) -> Result<T, Box<dyn std::error::Error>> {
    let config = bincode::config::standard();
    let (value, used) = bincode::serde::decode_from_slice(bytes, config)?;
    if used != bytes.len() {
        return Err("trailing bytes".into());
    }
    check_encoding(bytes, &value)?;
    Ok(value)
}

fn check_encoding<T: serde::Serialize>(
    bytes: &[u8],
    value: &T,
) -> Result<(), Box<dyn std::error::Error>> {
    let end = match_encoding(bytes, 0, value)?;
    if !statement_reader::matched_file(bytes, end) {
        return Err("noncanonical encoding".into());
    }
    Ok(())
}

/// Compare one serialized value at a byte cursor and return the next cursor.
fn match_encoding<T: serde::Serialize>(
    bytes: &[u8],
    pos: usize,
    value: &T,
) -> Result<usize, Error> {
    let mut remaining = Remaining { input: bytes, pos };
    bincode::serde::encode_into_std_write(value, &mut remaining, bincode::config::standard())?;
    Ok(remaining.pos)
}

fn match_gold_wire_table(bytes: &[u8], pos: usize, table: &[Vec<F>]) -> Option<usize> {
    statement_reader::match_wire_table(bytes, pos, table, |value| value.wire_word())
}

fn match_folded_tables(
    bytes: &[u8],
    pos: usize,
    coefficients: &[Vec<F>],
    evaluations: &[Vec<F>],
) -> Option<usize> {
    let Some(pos) = match_gold_wire_table(bytes, pos, coefficients) else {
        return None;
    };
    match_gold_wire_table(bytes, pos, evaluations)
}

fn match_gold_wire_row(bytes: &[u8], pos: usize, row: &[F]) -> Option<usize> {
    let matched = statement_reader::match_wire_vector(bytes, pos, row.len(), (), |i, pos| {
        match statement_reader::match_wire_word(bytes, pos, row[i].wire_word()) {
            Some(next) => Ok(next),
            None => Err(()),
        }
    });
    match matched {
        Ok(next) => Some(next),
        Err(()) => None,
    }
}

fn match_wire_path(bytes: &[u8], pos: usize, path: &[Digest512]) -> Option<usize> {
    let matched = statement_reader::match_wire_vector(bytes, pos, path.len(), (), |i, pos| {
        match statement_reader::match_chunk(bytes, pos, &path[i].0) {
            Some(next) => Ok(next),
            None => Err(()),
        }
    });
    match matched {
        Ok(next) => Some(next),
        Err(()) => None,
    }
}

fn match_wire_opening(
    bytes: &[u8],
    pos: usize,
    test: &[F],
    evaluations: &[Vec<F>],
    columns: &[Column<F, Digest512>],
) -> Option<usize> {
    let Some(pos) = match_gold_wire_row(bytes, pos, test) else {
        return None;
    };
    let Some(pos) = match_gold_wire_table(bytes, pos, evaluations) else {
        return None;
    };
    let matched = statement_reader::match_wire_vector(bytes, pos, columns.len(), (), |i, pos| {
        let column = &columns[i];
        let Some(pos) = match_gold_wire_row(bytes, pos, &column.values) else {
            return Err(());
        };
        match match_wire_path(bytes, pos, &column.path) {
            Some(next) => Ok(next),
            None => Err(()),
        }
    });
    match matched {
        Ok(next) => Some(next),
        Err(()) => None,
    }
}

fn match_batch_opening(
    bytes: &[u8],
    pos: usize,
    opening: &BatchOpening<F, Digest512>,
) -> Option<usize> {
    match_wire_opening(bytes, pos, &opening.test, &opening.evaluations, &opening.columns)
}

enum NttWireMismatch {
    Count,
    Tables,
    Opening,
    End,
}

fn match_wire_ntt_child(
    bytes: &[u8],
    pos: usize,
    child: &snarks::packed_ntt::CanonicalProof<F, BatchOpening<F, Digest512>>,
) -> Result<usize, NttWireMismatch> {
    let Some(pos) = match_folded_tables(bytes, pos, &child.coefficients, &child.evaluations) else {
        return Err(NttWireMismatch::Tables);
    };
    let Some(pos) = match_batch_opening(bytes, pos, &child.coefficient_opening) else {
        return Err(NttWireMismatch::Opening);
    };
    match match_batch_opening(bytes, pos, &child.evaluation_opening) {
        Some(end) => Ok(end),
        None => Err(NttWireMismatch::Opening),
    }
}

fn check_ntt_opening_status(
    bytes: &[u8],
    start: usize,
    end: usize,
    children: &[snarks::packed_ntt::CanonicalProof<F, BatchOpening<F, Digest512>>],
) -> Result<(), NttWireMismatch> {
    let Some(first) = statement_reader::ntt_children_start(bytes, start, children.len()) else {
        return Err(NttWireMismatch::Count);
    };
    let pos = statement_reader::match_ntt_children(first, children.len(), |index, pos| {
        match_wire_ntt_child(bytes, pos, &children[index])
    })?;
    if pos == end { Ok(()) } else { Err(NttWireMismatch::End) }
}

fn check_ntt_opening_encodings(
    bytes: &[u8],
    start: usize,
    end: usize,
    children: &[snarks::packed_ntt::CanonicalProof<F, BatchOpening<F, Digest512>>],
) -> Result<(), Error> {
    check_ntt_opening_status(bytes, start, end, children).map_err(|mismatch| match mismatch {
        NttWireMismatch::Count => "typed NTT child count differs from the wire".into(),
        NttWireMismatch::Tables => "typed NTT folded tables differ from the wire".into(),
        NttWireMismatch::Opening => "typed NTT batch opening differs from the wire".into(),
        NttWireMismatch::End => "typed NTT children differ from the wire range".into(),
    })
}

pub(super) fn statement_fields(bytes: &[u8]) -> Result<[([F; 728], F); 3], Error> {
    let parsed = statement_reader::statement(bytes).ok_or("invalid calibrated statement")?;
    let fields = parsed.map(|(mask, body)| (mask.map(F::new), F::new(body)));
    let [(la, lb), (ra, rb), (oa, ob)] = &fields;
    check_encoding(
        bytes,
        &(la.as_slice(), lb, ra.as_slice(), rb, oa.as_slice(), ob),
    )?;
    Ok(fields)
}

/// Bind the typed verifier setup to the independently provisioned public file.
pub(super) struct TrustedSetup<'a>(&'a classical::VerifierSetup);

impl<'a> TrustedSetup<'a> {
    pub(super) fn from_public_file(
        setup: &'a classical::VerifierSetup,
        public_file: &[u8],
    ) -> Result<Self, Error> {
        check_encoding(public_file, setup)?;
        Ok(Self(setup))
    }
}

/// Return the Hadamard and NTT wire lengths after successful verification.
pub(super) fn verify_files(
    bundle: &ProfileParameters<Parameters<BlockReedSolomonCode<F>>>,
    setup: &TrustedSetup<'_>,
    statement_bytes: &[u8],
    proof_bytes: Vec<u8>,
) -> Result<(usize, usize), Error> {
    verify_request(bundle, setup, Some(statement_bytes), proof_bytes)
}

/// Verify a request encoded as a canonical statement followed by its proof.
pub(super) fn verify_joined(
    bundle: &ProfileParameters<Parameters<BlockReedSolomonCode<F>>>,
    setup: &TrustedSetup<'_>,
    request: Vec<u8>,
) -> Result<(usize, usize), Error> {
    verify_request(bundle, setup, None, request)
}

fn verify_request(
    bundle: &ProfileParameters<Parameters<BlockReedSolomonCode<F>>>,
    setup: &TrustedSetup<'_>,
    statement_file: Option<&[u8]>,
    request: Vec<u8>,
) -> Result<(usize, usize), Error> {
    check_encoding(include_bytes!("public-vector/descriptor.bin"), bundle.profile())
        .map_err(|_| "verifier bundle differs from the calibrated profile")?;
    let (statement_bytes, proof_bytes) = match statement_file {
        Some(file) => (file, request.as_slice()),
        None => statement_reader::joined_files(&request).ok_or("invalid calibrated statement")?,
    };
    let [(la, lb), (ra, rb), (oa, ob)] = statement_fields(statement_bytes)?;
    let (relation, ntt, radix) = statement_reader::proof(
        proof_bytes,
        &bundle.profile().id().0,
        classical::PROTOCOL_VERSION,
    )
    .ok_or("invalid calibrated proof")?;
    let proof: WireProof = read(proof_bytes)?;
    let (typed_profile, typed_version) = proof.wire_header();
    statement_reader::proof_prefix(proof_bytes, typed_profile, typed_version)
        .ok_or("typed proof header differs from the wire")?;
    check_ntt_opening_encodings(proof_bytes, ntt, radix, proof.wire_ntt_children())?;
    drop(request);
    let statement = pbs::Statement {
        left_a: &la,
        left_b: lb,
        right_a: &ra,
        right_b: rb,
        output_a: &oa,
        output_b: ob,
    };
    classical::verify::<F, E, _>(bundle, setup.0, &statement, &proof)?;
    Ok((ntt - relation, radix - ntt))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn batch_opening_matches_a_range_inside_the_proof() {
        let opening = BatchOpening {
            test: vec![F::new(251)],
            evaluations: vec![vec![F::new(3)]],
            columns: vec![Column {
                values: vec![F::new(42)],
                path: vec![Digest512([7; 64])],
            }],
        };
        let encoded = bincode::serde::encode_to_vec(&opening, bincode::config::standard()).unwrap();
        let mut file = vec![11, 22];
        let start = file.len();
        file.extend_from_slice(&encoded);
        let end = file.len();
        file.push(33);

        assert_eq!(match_encoding(&file, start, &opening).unwrap(), end);
        assert_eq!(match_batch_opening(&file, start, &opening).unwrap(), end);
        assert!(check_encoding(&file[start..end], &opening).is_ok());
        assert!(check_encoding(&file[start..], &opening).is_err());
        assert!(match_encoding(&file[..end - 1], start, &opening).is_err());
        file[end - 1] ^= 1;
        assert!(match_encoding(&file, start, &opening).is_err());
        assert!(match_batch_opening(&file, start, &opening).is_none());
    }

    #[test]
    fn ntt_children_match_both_openings_at_their_wire_offsets() {
        let opening = BatchOpening {
            test: vec![F::new(7)],
            evaluations: vec![],
            columns: vec![],
        };
        let first = snarks::packed_ntt::CanonicalProof {
            coefficients: vec![vec![F::new(251), F::new(u64::MAX)]],
            evaluations: vec![vec![F::new(9)]],
            coefficient_opening: opening.clone(),
            evaluation_opening: opening,
        };
        let mut second = first.clone();
        second.evaluation_opening.test[0] = F::new(17);
        let children = vec![first, second];
        let encoded =
            bincode::serde::encode_to_vec(&children, bincode::config::standard()).unwrap();
        let mut file = vec![11, 22];
        let start = file.len();
        file.extend_from_slice(&encoded);
        let end = file.len();
        file.push(33);

        assert!(check_ntt_opening_encodings(&file, start, end, &children).is_ok());
        assert!(check_ntt_opening_encodings(&file, start, end + 1, &children).is_err());
        assert!(check_ntt_opening_encodings(&file, start, end, &children[..1]).is_err());
        file[end - 3] ^= 1;
        assert!(check_ntt_opening_encodings(&file, start, end, &children).is_err());
    }
}

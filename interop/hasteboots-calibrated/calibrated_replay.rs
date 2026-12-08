//! Local fixture replay. The public setup is rederived from the fixed *test*
//! key before any submitted proof is decoded. Never use this test key in production.
#[path = "calibrated/statement_reader.rs"]
mod statement_reader;
#[path = "calibrated/entry.rs"]
mod entry;
use entry::{read, WireProof};

use algebra::matrix_weighted::MatrixPair;
use algebra::{
    Field, Goldilocks as F, GoldilocksExtension3 as E,
    utils::{Block, Prg},
};
use fhe_core::SecretKeyPack;
use pcs::{
    classical_profile::{Backend, ClassicalProfile, Role, Specification},
    matrix_weighted::{BatchOpening, Opening},
    utils::hash::Digest512,
};
use rand::{SeedableRng, rngs::StdRng};
use snarks::packed_pbs::{self as pbs, canonical::classical};
use std::{
    fs,
    io::{self, BufRead, Read, Seek, SeekFrom},
    path::{Path, PathBuf},
};
use vfhe::bfhe::{Evaluator, GOLDILOCKS_BINARY_128_BITS_PARAMETERS};

// Identify the terminal native field-request frame without copying the inherited transcript.
fn field_request(input: &[u8], label: &[u8]) -> Option<u64> {
    let size = 17 + label.len() + 24;
    let frame = &input[input.len().checked_sub(size)?..];
    let descriptor = 9 + label.len();
    if frame[0] != 4
        || frame[1..9] != (label.len() as u64).to_le_bytes()
        || &frame[9..descriptor] != label
        || frame[descriptor..descriptor + 8] != 24u64.to_le_bytes()
        || frame[descriptor + 8..descriptor + 24] != u128::from(F::MODULUS_VALUE).to_le_bytes()
    {
        return None;
    }
    Some(u64::from_le_bytes(
        frame[descriptor + 24..].try_into().unwrap(),
    ))
}

fn opening_field(input: &[u8]) -> Option<(usize, u64)> {
    [
        b"mw random linear test".as_slice(),
        b"mw batch random linear test",
    ]
    .iter()
    .enumerate()
    .find_map(|(kind, label)| field_request(input, label).map(|n| (kind, n)))
}

#[derive(Default)]
struct Reader {
    id: u64,
    input: Vec<u8>,
    chunks: Vec<Vec<u8>>,
    offset: usize,
}

fn assert_same_readers(actual: &[Reader], expected: &[Reader]) {
    assert_eq!(actual.len(), expected.len());
    for (actual, expected) in actual.iter().zip(expected) {
        assert_eq!(actual.input, expected.input);
        assert_eq!(actual.chunks, expected.chunks);
        assert_eq!(actual.offset, expected.offset);
    }
}

// The first opening field key retains the complete zerocheck transcript. Walk
// frame boundaries so labels occurring in submitted messages cannot match.
fn message_frame(input: &[u8], wanted: &[u8]) -> std::ops::Range<usize> {
    let mut remaining = input;
    while !remaining.is_empty() {
        let start = input.len() - remaining.len();
        let kind = remaining[0];
        let label_len = u64::from_le_bytes(remaining[1..9].try_into().unwrap()) as usize;
        let label = &remaining[9..9 + label_len];
        remaining = &remaining[9 + label_len..];
        let message_len = u64::from_le_bytes(remaining[..8].try_into().unwrap()) as usize;
        remaining = &remaining[8 + message_len..];
        if kind == 1 && label == wanted {
            return start..input.len() - remaining.len();
        }
    }
    panic!(
        "missing transcript frame {}",
        String::from_utf8_lossy(wanted)
    )
}

fn capture_zero(verify: impl FnOnce()) -> (Vec<Reader>, Option<Vec<u8>>) {
    capture_serial_readers(false, verify)
}

fn capture_serial_readers(
    include_opening: bool,
    verify: impl FnOnce(),
) -> (Vec<Reader>, Option<Vec<u8>>) {
    use helper::classical_transcript::audit::{ReaderEvent, observe_with_reader_events};
    use std::sync::{Arc, Mutex};

    let capture = Arc::new(Mutex::new((Vec::<Reader>::new(), None)));
    let observed = Arc::clone(&capture);
    let guard = observe_with_reader_events(
        |_| {},
        move |event| {
            let mut state = observed.lock().unwrap();
            let (history, parent) = &mut *state;
            if parent.is_some() && !include_opening {
                return;
            }
            match event {
                ReaderEvent::Start { reader, input } => {
                    if parent.is_none() && opening_field(input).is_some() {
                        *parent = Some(
                            input[..message_frame(input, b"packed relation terminal values").end]
                                .to_vec(),
                        );
                        if !include_opening {
                            return;
                        }
                    }
                    assert!(history.iter().all(|r| r.id != reader));
                    history.push(Reader {
                        id: reader,
                        input: input.to_vec(),
                        ..Default::default()
                    });
                }
                ReaderEvent::Output {
                    reader,
                    offset,
                    bytes,
                } => {
                    let current = history.last_mut().expect("reader must start before output");
                    assert_eq!(
                        reader, current.id,
                        "unexpected interleaving in the serial zerocheck"
                    );
                    assert_eq!(
                        offset, current.offset as u128,
                        "noncontiguous reader output"
                    );
                    current.offset += bytes.len();
                    current.chunks.push(bytes.to_vec());
                }
            }
        },
    )
    .unwrap();
    verify();
    drop(guard);
    Arc::into_inner(capture).unwrap().into_inner().unwrap()
}

fn capture_sha512<T>(run: impl FnOnce() -> T) -> (T, Vec<Digest512>) {
    use std::sync::{Arc, Mutex};

    let hashes = Arc::new(Mutex::new(Vec::new()));
    let observed = Arc::clone(&hashes);
    let guard = pcs::utils::hash::audit::observe(move |digest| {
        observed.lock().unwrap().push(digest);
    })
    .unwrap();
    let result = run();
    drop(guard);
    (result, Arc::into_inner(hashes).unwrap().into_inner().unwrap())
}

fn write_readers(path: &Path, input: &[u8], history: &[Reader]) {
    let encoding = bincode::config::standard();
    let trace: Vec<_> = history
        .iter()
        .map(|r| {
            let shared = input
                .iter()
                .zip(&r.input)
                .take_while(|(a, b)| a == b)
                .count();
            (shared, &r.input[shared..], &r.chunks)
        })
        .collect();
    fs::write(
        path,
        bincode::serde::encode_to_vec(trace, encoding).unwrap(),
    )
    .unwrap();
}

// The first transform has one row-point field followed by a compression
// field per coefficient variable. Count its field and receipt observations
// from the native audit stream up to the start of its first PCS reader.
#[derive(Default)]
struct NttField {
    requested: u64,
    key_bytes: usize,
    receipt_bytes: usize,
    draws: u64,
    accepted: u64,
}

#[derive(Default)]
struct NttSampling {
    parent: usize,
    bound: usize,
    folded: usize,
    active: bool,
    records: Vec<NttField>,
    observations: u64,
    volume: u128,
}

impl NttSampling {
    fn start(&mut self, input: &[u8]) {
        let row = b"packed NTT atomic row points v2";
        let compression = b"packed NTT coefficient compression";
        if !self.active {
            if !self.records.is_empty() || field_request(input, row).is_none() {
                return;
            }
            let frame = message_frame(input, b"packed tensor NTT v2");
            self.parent = frame.start;
            self.bound = frame.end;
            self.active = true;
        }
        if opening_field(input).is_some() {
            self.active = false;
            return;
        }
        if let Some(n) = field_request(input, row).or_else(|| field_request(input, compression)) {
            if self.records.len() == 1 {
                self.folded = message_frame(input, b"packed NTT folded polynomials").len();
            }
            self.records.push(NttField {
                requested: n,
                key_bytes: input.len(),
                ..Default::default()
            });
        } else {
            assert!(input.starts_with(b"HasteBoots consumed field bytes v1"));
            let record = self.records.last_mut().unwrap();
            assert_eq!(record.receipt_bytes, 0);
            record.receipt_bytes = input.len();
        }
    }
    fn output(&mut self, offset: u128, bytes: &[u8]) {
        if !self.active {
            return;
        }
        let record = self.records.last_mut().unwrap();
        if record.receipt_bytes == 0 {
            assert_eq!(offset, 8 * u128::from(record.draws));
            let word = u64::from_le_bytes(bytes.try_into().unwrap());
            record.draws += 1;
            record.accepted += u64::from(word < F::MODULUS_VALUE);
        } else {
            assert_eq!((offset, bytes.len()), (0, 64));
        }
    }
}

// An NTT loop ends at the second batch index response of its last
// child. Merkle workers use a separate hash interface.
#[derive(Default)]
struct NttStage {
    rows: usize,
    compressions: usize,
    batches: usize,
    indices: usize,
    readers: usize,
    observations: usize,
    volume: u128,
    last_index: Option<(u64, usize)>,
    returned_bytes: Option<usize>,
    pending_parent: Option<Vec<u8>>,
    matched_next: bool,
}

fn column_request_bytes(input: &[u8]) -> usize {
    let label = b"mw atomic column block v5";
    let frame = &input[input.len() - (25 + label.len())..];
    assert_eq!(frame[0], 2);
    assert_eq!(&frame[1..9], &(label.len() as u64).to_le_bytes());
    assert_eq!(&frame[9..9 + label.len()], label);
    assert_eq!(
        &frame[9 + label.len()..17 + label.len()],
        &8u64.to_le_bytes()
    );
    u64::from_le_bytes(frame[17 + label.len()..].try_into().unwrap()) as usize
}

fn append_frame(parent: &mut Vec<u8>, kind: u8, label: &[u8], bytes: &[u8]) {
    parent.push(kind);
    parent.extend_from_slice(&(label.len() as u64).to_le_bytes());
    parent.extend_from_slice(label);
    parent.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
    parent.extend_from_slice(bytes);
}

impl NttStage {
    fn start(&mut self, reader: u64, input: &[u8], children: usize) {
        if self.returned_bytes.is_some() {
            if let Some(parent) = self.pending_parent.take() {
                assert!(
                    input.starts_with(&parent),
                    "next reader lost the final NTT parent"
                );
                self.matched_next = true;
            }
            return;
        }
        let row = field_request(input, b"packed NTT atomic row points v2").is_some();
        if self.rows == 0 && !row {
            return;
        }
        if row {
            assert_eq!(self.indices, 2 * self.rows);
            self.rows += 1;
        } else if field_request(input, b"packed NTT coefficient compression").is_some() {
            self.compressions += 1;
        } else if field_request(input, b"mw batch random linear test").is_some() {
            self.batches += 1;
        } else if !input.starts_with(b"HasteBoots consumed field bytes v1") {
            let bytes = column_request_bytes(input);
            self.indices += 1;
            assert_eq!(self.batches, self.indices);
            if self.indices == 2 * children {
                self.last_index = Some((reader, bytes));
                self.pending_parent = Some(input.to_vec());
            }
        }
        self.readers += 1;
        self.charge(input.len());
    }

    fn charge(&mut self, key_bytes: usize) {
        self.observations += 1;
        self.volume += 1 + key_bytes as u128;
    }

    fn output(&mut self, reader: u64, key_bytes: usize, offset: u128, bytes: &[u8]) {
        if self.rows == 0 || self.returned_bytes.is_some() {
            return;
        }
        self.charge(key_bytes);
        if let Some((last, expected)) = self.last_index {
            assert_eq!((reader, offset, bytes.len()), (last, 0, expected));
            let parent = self.pending_parent.as_mut().unwrap();
            append_frame(parent, 3, b"mw atomic column block v5", bytes);
            self.returned_bytes = Some(parent.len());
        }
    }
}

#[derive(Default, PartialEq, Eq)]
enum ForkReader {
    #[default]
    Seed,
    Checkpoint,
    Identity,
    Receipt,
    Collector,
    Done,
}

#[derive(Default)]
struct LookupFork {
    checkpoint: Vec<u8>,
    checkpoint_digest: Vec<u8>,
    next: ForkReader,
    reader: Option<u64>,
    pending: Vec<u8>,
    seed: Vec<u8>,
    grouped: usize,
    flattened: usize,
    retained: usize,
    child: usize,
    observations: usize,
    volume: u128,
}

impl LookupFork {
    fn start(&mut self, reader: u64, input: &[u8], prepared: usize, jobs: usize, rows: usize) {
        if prepared == 0 || self.next == ForkReader::Done {
            return;
        }
        let identity = b"typed extension identity";
        match self.next {
            ForkReader::Seed => {
                let mut at = prepared;
                let mut message = |label: &[u8]| {
                    let frame = message_frame(&input[at..], label);
                    assert_eq!(frame.start, 0);
                    let start = at + 17 + label.len();
                    at += frame.end;
                    &input[start..at]
                };
                let grouped = message(b"shared lookup grouped multiplicities");
                let flattened = message(b"extension lookup multiplicities");
                let groups: Vec<Vec<F>> = read(grouped).unwrap();
                let flat: Vec<F> = read(flattened).unwrap();
                assert!(groups.iter().all(|row| row.len() == rows));
                assert_eq!(groups.len(), jobs);
                assert!(groups.iter().flatten().eq(&flat));
                self.grouped = grouped.len();
                self.flattened = flattened.len();
                let mut suffix = Vec::new();
                append_frame(
                    &mut suffix,
                    6,
                    b"classical extension lookup child v1",
                    b"packed extension tuple lookup",
                );
                append_frame(
                    &mut suffix,
                    2,
                    b"classical child seed",
                    &64u64.to_le_bytes(),
                );
                assert_eq!(&input[at..], suffix);
                self.pending = input.to_vec();
                self.next = ForkReader::Checkpoint;
            }
            ForkReader::Checkpoint => {
                assert_eq!(self.seed.len(), 64);
                append_frame(&mut self.pending, 3, b"classical child seed", &self.seed);
                self.retained = self.pending.len();
                append_frame(&mut self.pending, 8, b"parent checkpoint", &[]);
                assert!(
                    input == self.pending,
                    "lookup parent checkpoint differs from the seed transcript"
                );
                self.checkpoint = std::mem::take(&mut self.pending);
                self.next = ForkReader::Identity;
            }
            ForkReader::Identity => {
                assert_eq!(field_request(input, identity), Some(0));
                let seed = message_frame(input, b"parent seed");
                assert_eq!(&input[seed.end - 64..seed.end], self.seed);
                self.pending = input.to_vec();
                self.next = ForkReader::Receipt;
            }
            ForkReader::Receipt => {
                assert_eq!(input, b"HasteBoots consumed field bytes v1");
                self.next = ForkReader::Collector;
            }
            ForkReader::Collector => {
                assert!(
                    input.starts_with(&self.pending),
                    "lookup sampler lost its initialized child"
                );
                assert_eq!(
                    field_request(input, b"extension tuple hash challenge"),
                    Some(3)
                );
                let first = message_frame(&input[self.child..], b"shared lookup challenge request");
                assert_eq!(first.start, 0);
                self.pending = Vec::new();
                self.next = ForkReader::Done;
                return;
            }
            ForkReader::Done => unreachable!(),
        }
        self.reader = Some(reader);
        self.observations += 1;
        self.volume += 1 + input.len() as u128;
    }

    fn output(&mut self, reader: u64, size: usize, offset: u128, bytes: &[u8]) {
        if self.reader != Some(reader) || self.next == ForkReader::Done {
            return;
        }
        assert_eq!((offset, bytes.len()), (0, 64));
        match self.next {
            ForkReader::Checkpoint => self.seed = bytes.to_vec(),
            ForkReader::Identity => self.checkpoint_digest = bytes.to_vec(),
            ForkReader::Collector => {
                let mut receipt = [0u8; 80];
                receipt[16..].copy_from_slice(bytes);
                append_frame(&mut self.pending, 5, b"typed extension identity", &receipt);
                self.child = self.pending.len();
            }
            _ => panic!("unexpected output during lookup fork"),
        }
        self.reader = None;
        self.observations += 1;
        self.volume += 1 + size as u128;
    }
}

// Reconstruct each consumed-field receipt and check it against the next
// reader key, through the handoff to the first lookup sumcheck reader.
#[derive(Default)]
struct LookupCollector {
    fields: [usize; 3],
    draws: [usize; 3],
    kind: usize,
    requested: u64,
    accepted: u64,
    phase: Option<u64>,
    receipt: Option<u64>,
    consumed: Vec<u8>,
    parent: Vec<u8>,
    observations: usize,
    volume: u128,
    equality_words: u64,
    returned: Option<usize>,
}

const LOOKUP_FIELDS: [&[u8]; 3] = [
    b"extension tuple hash challenge",
    b"extension tuple reciprocal challenge",
    b"shared lookup equality point",
];

impl LookupCollector {
    fn start(&mut self, id: u64, input: &[u8], jobs: usize) {
        if self.returned.is_some() {
            return;
        }
        if self.phase.take().is_some() {
            let Some(body) = input.strip_prefix(b"HasteBoots consumed field bytes v1") else {
                panic!("missing lookup field receipt");
            };
            assert_eq!(body, self.consumed);
            assert_eq!(self.accepted, self.requested);
            self.receipt = Some(id);
        } else {
            assert!(self.receipt.is_none());
            assert!(
                input.starts_with(&self.parent),
                "lookup field lost the preceding receipt"
            );
            let Some((kind, n)) = LOOKUP_FIELDS
                .iter()
                .enumerate()
                .find_map(|(kind, label)| field_request(input, label).map(|n| (kind, n)))
            else {
                assert_eq!(self.fields[2], jobs);
                assert_eq!(
                    field_request(input, b"scalar batch common challenge"),
                    Some(3)
                );
                let suffix = &input[self.parent.len()..];
                let statement = message_frame(suffix, b"independent scalar sumcheck batch v1");
                assert_eq!(statement.start, 0);
                assert_eq!(
                    message_frame(&suffix[statement.end..], b"scalar batch round messages").start,
                    0
                );
                self.returned = Some(self.parent.len());
                self.parent.clear();
                return;
            };
            match kind {
                0 => {
                    assert!(self.fields[0] == 0 || self.kind == 1);
                    assert_eq!(n, 3);
                }
                1 => {
                    assert!(self.fields[0] > 0 && self.fields[2] == 0);
                    assert_eq!(n, 3);
                }
                _ => {
                    assert_eq!(self.fields[0], jobs);
                    assert!(self.kind != 0 && n > 0 && n % 3 == 0);
                    if self.fields[2] == 0 {
                        let suffix = &input[self.parent.len()..];
                        let frame = message_frame(suffix, b"shared lookup helper roots");
                        assert_eq!(frame.start, 0);
                        let roots: Vec<Digest512> =
                            read(&suffix[17 + b"shared lookup helper roots".len()..frame.end])
                                .unwrap();
                        assert_eq!(roots.len(), self.fields[0]);
                        self.equality_words = n;
                    }
                    assert_eq!(n, self.equality_words);
                }
            }
            self.kind = kind;
            self.fields[kind] += 1;
            self.phase = Some(id);
            self.requested = n;
            self.accepted = 0;
            self.consumed.clear();
            self.parent = input.to_vec();
        }
        self.charge(input.len());
    }

    fn charge(&mut self, key: usize) {
        self.observations += 1;
        self.volume += 1 + key as u128;
    }

    fn output(&mut self, id: u64, key: usize, offset: u128, bytes: &[u8]) {
        if self.phase == Some(id) {
            assert_eq!(offset, self.consumed.len() as u128);
            assert!(self.accepted < self.requested);
            let word = u64::from_le_bytes(bytes.try_into().unwrap());
            self.accepted += u64::from(word < F::MODULUS_VALUE);
            self.draws[self.kind] += 1;
            self.consumed.extend_from_slice(bytes);
        } else if self.receipt == Some(id) {
            assert_eq!((offset, bytes.len()), (0, 64));
            let mut response = (self.consumed.len() as u128).to_le_bytes().to_vec();
            response.extend_from_slice(bytes);
            append_frame(&mut self.parent, 5, LOOKUP_FIELDS[self.kind], &response);
            self.receipt = None;
        } else {
            return;
        }
        self.charge(key);
    }
}

const SCALAR_CHALLENGE: &[u8] = b"scalar batch common challenge";

fn take_lookup_message<'a>(input: &mut &'a [u8], label: &[u8]) -> &'a [u8] {
    let range = message_frame(input, label);
    assert_eq!(range.start, 0);
    let body = &input[17 + label.len()..range.end];
    *input = &input[range.end..];
    body
}

#[derive(Default, PartialEq, Eq)]
enum BodyReader {
    #[default]
    Scalar,
    Receipt,
    Checkpoint,
    Fingerprint,
    Helper,
    Done,
}

#[derive(Default)]
struct LookupBody {
    next: BodyReader,
    active: Option<u64>,
    child: Vec<u8>,
    parent: Vec<u8>,
    consumed: Vec<u8>,
    accepted: usize,
    degrees: Vec<usize>,
    packets: Vec<usize>,
    draws: Vec<usize>,
    statement: usize,
    scalar_bytes: usize,
    scalar_observations: usize,
    scalar_volume: u128,
    terminal: usize,
    source_values: Vec<Vec<F>>,
    close_observations: usize,
    close_volume: u128,
    helper_parent: usize,
}

#[derive(Clone, Copy)]
struct ComparisonLayout {
    helpers: usize,
    variables: usize,
    helper_matrix_words: u64,
}

const BLIND_COMPARISON: ComparisonLayout = ComparisonLayout {
    helpers: 8,
    variables: 21,
    helper_matrix_words: 9216,
};
const FINAL_COMPARISON: ComparisonLayout = ComparisonLayout {
    helpers: 13,
    variables: 11,
    helper_matrix_words: 288,
};

impl LookupBody {
    fn charge(&mut self, size: usize, scalar: bool) {
        if scalar {
            self.scalar_observations += 1;
            self.scalar_volume += 1 + size as u128;
        } else {
            self.close_observations += 1;
            self.close_volume += 1 + size as u128;
        }
    }

    fn start(
        &mut self,
        id: u64,
        input: &[u8],
        entry: usize,
        fork: &mut LookupFork,
        layout: ComparisonLayout,
    ) {
        if self.next == BodyReader::Done {
            return;
        }
        match self.next {
            BodyReader::Scalar => {
                assert_eq!(field_request(input, SCALAR_CHALLENGE), Some(3));
                let mut suffix = if self.packets.is_empty() {
                    let mut suffix = &input[entry..];
                    let stmt =
                        take_lookup_message(&mut suffix, b"independent scalar sumcheck batch v1");
                    self.statement = stmt.len();
                    let (infos, claims): (Vec<(usize, usize)>, Vec<E>) = read(stmt).unwrap();
                    assert_eq!(
                        (infos.len(), claims.len()),
                        (2 * layout.helpers, 2 * layout.helpers)
                    );
                    for (i, (deg, n)) in infos.into_iter().enumerate() {
                        assert_eq!(n, layout.variables);
                        if i % 2 == 0 {
                            assert_eq!(deg, 1);
                        } else {
                            assert!((3..=4).contains(&deg));
                        }
                        self.degrees.push(deg);
                    }
                    suffix
                } else {
                    input
                        .strip_prefix(self.child.as_slice())
                        .expect("lost preceding scalar receipt")
                };
                let packet = take_lookup_message(&mut suffix, b"scalar batch round messages");
                let (index, values): (usize, Vec<Vec<E>>) = read(packet).unwrap();
                assert_eq!(index, self.packets.len());
                assert_eq!(values.len(), self.degrees.len());
                for (v, d) in values.iter().zip(&self.degrees) {
                    assert_eq!(v.len(), d + 1);
                }
                self.packets.push(packet.len());
                self.consumed.clear();
                self.accepted = 0;
                self.child = input.to_vec();
                self.charge(input.len(), true);
            }
            BodyReader::Receipt => {
                assert_eq!(
                    input.strip_prefix(b"HasteBoots consumed field bytes v1"),
                    Some(self.consumed.as_slice())
                );
                self.charge(input.len(), true);
            }
            BodyReader::Checkpoint => {
                assert!(
                    input == fork.checkpoint,
                    "lookup close changed the retained parent checkpoint"
                );
                self.parent = std::mem::take(&mut fork.checkpoint);
                self.parent.truncate(fork.retained);
                self.charge(input.len(), false);
            }
            BodyReader::Fingerprint => {
                let mut suffix = input
                    .strip_prefix(self.child.as_slice())
                    .expect("wrong scalar return transcript");
                let terminal = take_lookup_message(&mut suffix, b"shared lookup terminal values");
                let (sources, helpers): (Vec<Vec<F>>, Vec<E>) = read(terminal).unwrap();
                assert_eq!(helpers.len(), layout.helpers);
                assert_eq!(sources.len(), 2 * layout.helpers + 1);
                assert!(sources.iter().all(|v| v.len() == 4));
                self.source_values = sources;
                self.terminal = terminal.len();
                let mut request = Vec::new();
                append_frame(
                    &mut request,
                    2,
                    b"classical child finish",
                    &64u64.to_le_bytes(),
                );
                assert_eq!(suffix, request);
                self.charge(input.len(), false);
            }
            BodyReader::Helper => {
                assert_eq!(
                    field_request(input, b"mw random linear test"),
                    Some(layout.helper_matrix_words)
                );
                assert!(
                    input.starts_with(&self.parent),
                    "helper opening lost the lookup fingerprint"
                );
                self.helper_parent = self.parent.len();
                self.parent = Vec::new();
                self.next = BodyReader::Done;
                return;
            }
            BodyReader::Done => unreachable!(),
        }
        self.active = Some(id);
    }

    fn output(
        &mut self,
        id: u64,
        key: usize,
        offset: u128,
        bytes: &[u8],
        checkpoint: &[u8],
        layout: ComparisonLayout,
    ) {
        if self.active != Some(id) {
            return;
        }
        match self.next {
            BodyReader::Scalar => {
                assert_eq!(offset, self.consumed.len() as u128);
                let word = u64::from_le_bytes(bytes.try_into().unwrap());
                self.consumed.extend_from_slice(bytes);
                self.accepted += usize::from(word < F::MODULUS_VALUE);
                self.charge(key, true);
                if self.accepted == 3 {
                    self.draws.push(self.consumed.len() / 8);
                    self.next = BodyReader::Receipt;
                    self.active = None;
                }
            }
            BodyReader::Receipt => {
                assert_eq!((offset, bytes.len()), (0, 64));
                let mut receipt = (self.consumed.len() as u128).to_le_bytes().to_vec();
                receipt.extend_from_slice(bytes);
                append_frame(&mut self.child, 5, SCALAR_CHALLENGE, &receipt);
                self.charge(key, true);
                self.scalar_bytes = self.child.len();
                self.next = if self.packets.len() == layout.variables {
                    BodyReader::Checkpoint
                } else {
                    BodyReader::Scalar
                };
                self.active = None;
            }
            BodyReader::Checkpoint => {
                assert_eq!(offset, 0);
                assert_eq!(bytes, checkpoint);
                self.charge(key, false);
                self.next = BodyReader::Fingerprint;
                self.active = None;
            }
            BodyReader::Fingerprint => {
                assert_eq!((offset, bytes.len()), (0, 64));
                append_frame(
                    &mut self.parent,
                    7,
                    b"classical extension lookup child v1",
                    bytes,
                );
                self.charge(key, false);
                self.next = BodyReader::Helper;
                self.active = None;
            }
            _ => unreachable!(),
        }
    }
}

#[derive(Default)]
struct ComparisonOpening {
    field_key: usize,
    requested: usize,
    draws: usize,
    accepted: usize,
    index_key: usize,
    returned: usize,
    observations: usize,
    volume: u128,
}

#[derive(Default, PartialEq, Eq)]
enum OpeningReader {
    #[default]
    Field,
    Receipt,
    Columns,
    Done,
}

// A first-original registry owner can precede the slot whose value generated the claim.
struct SourceBinding {
    slot: usize,
    owner: usize,
    payload: Vec<u8>,
}

// Check the parent after every opening, including the transition from the
// eighth helper to the deferred source opening batch.
#[derive(Default)]
struct ComparisonOpenings {
    next: OpeningReader,
    reader: Option<u64>,
    consumed: Vec<u8>,
    parent: Vec<u8>,
    pending_field: Vec<u8>,
    openings: Vec<ComparisonOpening>,
    sources: Vec<SourceBinding>,
    claim_bytes: usize,
    sealed_parent: usize,
}

impl ComparisonOpenings {
    fn bind_sources(
        &mut self,
        mut suffix: &[u8],
        registry: &[u8],
        values: &[Vec<F>],
        variables: usize,
    ) {
        let entries: Vec<(Digest512, pcs::matrix_weighted::Commitment<Digest512>)> =
            read(registry).unwrap();
        assert_eq!(entries.len(), values.len());
        let seal = message_frame(suffix, b"packed deferred opening seal v1");
        self.claim_bytes = seal.start;
        let mut claims = &suffix[..seal.start];
        suffix = &suffix[seal.start..];
        while !claims.is_empty() {
            assert!(self.sources.len() < entries.len());
            let payload = take_lookup_message(&mut claims, b"packed deferred opening claim v1");
            let (ordinal, slot, query, value): (usize, usize, Vec<MatrixPair<F>>, Vec<F>) =
                read(payload).unwrap();
            assert_eq!(ordinal, self.sources.len());
            assert!(self.sources.last().is_none_or(|prev| prev.slot < slot));
            assert_eq!(query.len(), variables);
            assert!(query.iter().all(|pair| pair.validate(4).is_ok()));
            assert_eq!(value, values[slot]);
            let entry = &entries[slot];
            let owner = entries
                .iter()
                .position(|e| e.0 == entry.0 && e.1.root == entry.1.root)
                .unwrap();
            assert!(self.sources.iter().all(|claim| claim.owner != owner));
            let payload = bincode::serde::encode_to_vec(
                (&entry.0, &entry.1, vec![query], vec![value]),
                bincode::config::standard(),
            )
            .unwrap();
            self.sources.push(SourceBinding {
                slot,
                owner,
                payload,
            });
        }
        let counts: (usize, usize) = read(take_lookup_message(
            &mut suffix,
            b"packed deferred opening seal v1",
        ))
        .unwrap();
        assert_eq!(counts, (self.sources.len(), self.sources.len()));
        assert!(counts.0 > 0);
        self.sources.sort_by_key(|c| c.owner);
    }
    fn start(
        &mut self,
        id: u64,
        input: &[u8],
        registry_start: usize,
        values: &[Vec<F>],
        half: usize,
    ) {
        let layout = if half == 2 {
            FINAL_COMPARISON
        } else {
            BLIND_COMPARISON
        };
        if self.next == OpeningReader::Done {
            return;
        }
        match self.next {
            OpeningReader::Field => {
                assert!(
                    input.starts_with(&self.parent),
                    "changed parent after helper opening"
                );
                let mut suffix = &input[self.parent.len()..];
                let index = self.openings.len();
                if index == layout.helpers {
                    let mut registry_tail = &input[registry_start..];
                    let registry = take_lookup_message(
                        &mut registry_tail,
                        b"packed deferred opening registry v1",
                    );
                    self.bind_sources(suffix, registry, values, layout.variables - 2);
                    let seal = message_frame(suffix, b"packed deferred opening seal v1");
                    self.sealed_parent = self.parent.len() + seal.end;
                    suffix = &suffix[seal.end..];
                }
                if index == layout.helpers + self.sources.len() {
                    let (binding, challenge, words): (&[u8], &[u8], u64) = match half {
                        0 => (
                            b"packed canonical shared radix decomposition v1",
                            b"packed linear independent challenges",
                            4,
                        ),
                        1 => (
                            b"packed accumulator canonical linkage v1",
                            b"accumulator independent lane challenges",
                            4,
                        ),
                        2 => (
                            b"packed zerocheck v1",
                            b"packed zero atomic equality v4",
                            32,
                        ),
                        _ => unreachable!(),
                    };
                    take_lookup_message(&mut suffix, binding);
                    assert_eq!(field_request(input, challenge), Some(words));
                    self.next = OpeningReader::Done;
                    self.parent.clear();
                    return;
                }
                let requested = if index < layout.helpers {
                    assert_eq!(
                        field_request(input, b"mw random linear test"),
                        Some(layout.helper_matrix_words)
                    );
                    layout.helper_matrix_words as usize
                } else {
                    assert!(
                        take_lookup_message(&mut suffix, b"mw batched row-code v1")
                            == self.sources[index - layout.helpers].payload,
                        "source group {} changed its context, root, query or claimed row",
                        index - layout.helpers
                    );
                    assert_eq!(
                        field_request(input, b"mw batch random linear test"),
                        Some(if half == 2 { 256 } else { 8192 })
                    );
                    if half == 2 { 256 } else { 8192 }
                };
                self.parent = Vec::new();
                self.openings.push(ComparisonOpening {
                    field_key: input.len(),
                    requested,
                    ..Default::default()
                });
                self.consumed.clear();
                self.pending_field = input.to_vec();
            }
            OpeningReader::Receipt => {
                assert_eq!(
                    input.strip_prefix(b"HasteBoots consumed field bytes v1"),
                    Some(self.consumed.as_slice())
                );
            }
            OpeningReader::Columns => {
                assert!(
                    input.starts_with(&self.pending_field),
                    "helper column selection lost its field receipt"
                );
                self.pending_field = Vec::new();
                assert_eq!(column_request_bytes(input), 544 * 8);
                self.openings.last_mut().unwrap().index_key = input.len();
                self.parent = input.to_vec();
            }
            OpeningReader::Done => unreachable!(),
        }
        self.reader = Some(id);
        self.charge(input.len());
    }
    fn charge(&mut self, key: usize) {
        let o = self.openings.last_mut().unwrap();
        o.observations += 1;
        o.volume += 1 + key as u128;
    }
    fn output(&mut self, id: u64, key: usize, offset: u128, bytes: &[u8]) {
        if self.reader != Some(id) {
            return;
        }
        self.charge(key);
        let o = self.openings.last_mut().unwrap();
        match self.next {
            OpeningReader::Field => {
                assert_eq!(offset, self.consumed.len() as u128);
                o.draws += 1;
                o.accepted +=
                    usize::from(u64::from_le_bytes(bytes.try_into().unwrap()) < F::MODULUS_VALUE);
                self.consumed.extend_from_slice(bytes);
                if o.accepted == o.requested {
                    self.reader = None;
                    self.next = OpeningReader::Receipt;
                }
            }
            OpeningReader::Receipt => {
                assert_eq!((offset, bytes.len()), (0, 64));
                let mut receipt = (self.consumed.len() as u128).to_le_bytes().to_vec();
                receipt.extend_from_slice(bytes);
                append_frame(
                    &mut self.pending_field,
                    5,
                    if matches!(o.requested, 9216 | 288) {
                        b"mw random linear test"
                    } else {
                        b"mw batch random linear test"
                    },
                    &receipt,
                );
                self.reader = None;
                self.next = OpeningReader::Columns;
            }
            OpeningReader::Columns => {
                assert_eq!((offset, bytes.len()), (0, 544 * 8));
                append_frame(&mut self.parent, 3, b"mw atomic column block v5", bytes);
                o.returned = self.parent.len();
                self.reader = None;
                self.next = OpeningReader::Field;
            }
            OpeningReader::Done => unreachable!(),
        }
    }
}

// Follow one radix binding and linear relation from its inherited transcript to the comparison lookup.
#[derive(Default)]
struct RadixLinear {
    start: usize,
    shared: usize,
    bound: usize,
    assembled: usize,
    linear: usize,
    opening: usize,
    challenges: usize,
    openings: usize,
    indices: usize,
    sampler_count: usize,
    sampler_volume: u128,
    observations: usize,
    volume: u128,
    last_index: Option<(u64, usize)>,
    returned: Option<usize>,
    pending_parent: Option<Vec<u8>>,
    lookup_requests: usize,
    lookup_bindings: usize,
    lookup_registry_start: usize,
    lookup_prepared: usize,
}

impl RadixLinear {
    fn start_reader(
        &mut self,
        reader: u64,
        input: &[u8],
        inherited: Option<usize>,
        sources: usize,
    ) {
        let Some(parent) = inherited else { return };
        if self.returned.is_some() {
            if let Some(parent) = self.pending_parent.take() {
                assert!(
                    input.starts_with(&parent),
                    "lookup reader lost the linear parent"
                );
                let lookup = message_frame(
                    &input[parent.len()..],
                    b"canonical shared-query extension lookups v1",
                );
                assert_eq!(
                    lookup.start, 0,
                    "expected the first comparison lookup frame"
                );
                self.lookup_requests = parent.len() + lookup.end;
                let registry = message_frame(
                    &input[self.lookup_requests..],
                    b"packed deferred opening registry v1",
                );
                self.lookup_registry_start = self.lookup_requests + registry.start;
                self.lookup_prepared = self.lookup_requests + registry.end;
                let mut at = self.lookup_requests;
                while at < self.lookup_registry_start {
                    let frame = message_frame(
                        &input[at..],
                        b"packed canonical backend extension tuple lookup v1",
                    );
                    assert_eq!(frame.start, 0, "unexpected frame before lookup binding");
                    at += frame.end;
                    self.lookup_bindings += 1;
                }
                assert_eq!(at, self.lookup_registry_start);
            }
            return;
        }
        let field = b"packed linear independent challenges";
        if self.challenges == 0 {
            assert!(field_request(input, field).is_some());
            self.start = parent;
            let mut at = parent;
            let mut end = |name: &[u8]| {
                let frame = message_frame(&input[at..], name);
                assert_eq!(
                    frame.start,
                    0,
                    "unexpected radix frame before {}",
                    String::from_utf8_lossy(name)
                );
                at += frame.end;
                at
            };
            self.shared = end(b"packed canonical shared radix decomposition v1");
            self.bound = end(b"packed canonical backend radix decomposition v1");
            self.assembled = end(b"packed canonical decomposition borrow roots");
            self.linear = end(b"packed canonical linear relations v1");
        }
        if let Some(size) = field_request(input, field) {
            assert_eq!(size, 4);
            assert_eq!(self.openings, 0);
            assert_eq!(
                input.len(),
                self.linear + 300 * self.challenges + 131 + field.len()
            );
            self.challenges += 1;
        } else if field_request(input, b"mw random linear test").is_some() {
            if self.openings == 0 {
                self.opening = self.linear
                    + message_frame(&input[self.linear..], b"mw brakedown row-code v2").start;
            }
            self.openings += 1;
        } else if !input.starts_with(b"HasteBoots consumed field bytes v1") {
            let count = column_request_bytes(input);
            self.indices += 1;
            assert_eq!(self.indices, self.openings);
            if self.indices == sources {
                self.last_index = Some((reader, count));
                self.pending_parent = Some(input.to_vec());
            }
        }
        self.charge(input.len());
    }

    fn charge(&mut self, bytes: usize) {
        if self.challenges == 0 || self.returned.is_some() {
            return;
        }
        self.observations += 1;
        self.volume += 1 + bytes as u128;
        if self.openings == 0 {
            self.sampler_count += 1;
            self.sampler_volume += 1 + bytes as u128;
        }
    }

    fn output(&mut self, reader: u64, key: usize, offset: u128, bytes: &[u8]) {
        if self.returned.is_some() {
            return;
        }
        self.charge(key);
        if let Some((last, expected)) = self.last_index {
            assert_eq!((reader, offset, bytes.len()), (last, 0, expected));
            let parent = self.pending_parent.as_mut().unwrap();
            append_frame(parent, 3, b"mw atomic column block v5", bytes);
            self.returned = Some(parent.len());
        }
    }
}

// Meter the transcript readers of one invocation without retaining their inputs or outputs.
#[derive(Default)]
struct RadixComparison {
    radix: RadixLinear,
    fork: LookupFork,
    collector: LookupCollector,
    lookup_body: LookupBody,
    openings: ComparisonOpenings,
}

impl RadixComparison {
    fn start(
        &mut self,
        half: usize,
        reader: u64,
        input: &[u8],
        inherited: Option<usize>,
        sources: usize,
    ) {
        self.radix.start_reader(reader, input, inherited, sources);
        let prepared = self.radix.lookup_prepared;
        self.fork.start(reader, input, prepared, 8, 512);
        if self.fork.next == ForkReader::Done {
            self.collector.start(reader, input, 8);
        }
        if let Some(entry) = self.collector.returned {
            self.lookup_body
                .start(reader, input, entry, &mut self.fork, BLIND_COMPARISON);
        }
        if self.lookup_body.next == BodyReader::Done {
            self.openings.start(
                reader,
                input,
                self.radix.lookup_registry_start,
                &self.lookup_body.source_values,
                half,
            );
        }
    }

    fn output(&mut self, reader: u64, length: usize, offset: u128, bytes: &[u8]) {
        self.radix.output(reader, length, offset, bytes);
        self.fork.output(reader, length, offset, bytes);
        self.collector.output(reader, length, offset, bytes);
        self.lookup_body.output(
            reader,
            length,
            offset,
            bytes,
            &self.fork.checkpoint_digest,
            BLIND_COMPARISON,
        );
        self.openings.output(reader, length, offset, bytes);
    }

    fn returned(&self) -> Option<usize> {
        (self.openings.next == OpeningReader::Done)
            .then(|| self.openings.openings.last().unwrap().returned)
    }
    fn report(&self, case: &str, tag: &str) {
        if self.radix.challenges == 0 {
            return;
        }
        let r = &self.radix;
        let f = &self.fork;
        assert!(f.next == ForkReader::Done);
        println!(
            "{tag}LOOKUP_FORK {case} {} {} {} {} {} {}",
            f.grouped, f.flattened, f.retained, f.child, f.observations, f.volume
        );
        let c = &self.collector;
        println!(
            "{tag}LOOKUP_COLLECTOR {case} {} {} {} {} {} {} {} {} {} {}",
            c.fields[0],
            c.fields[1],
            c.fields[2],
            c.draws[0],
            c.draws[1],
            c.draws[2],
            c.equality_words,
            c.observations,
            c.volume,
            c.returned.expect("missing lookup sumcheck reader")
        );
        let body = &self.lookup_body;
        assert!(body.next == BodyReader::Done);
        println!(
            "{tag}LOOKUP_BODY {case} {} {} {} {} {} {} {} {}",
            body.statement,
            body.scalar_bytes,
            body.scalar_observations,
            body.scalar_volume,
            body.terminal,
            body.close_observations,
            body.close_volume,
            body.helper_parent
        );
        for (i, (size, draws)) in body.packets.iter().zip(&body.draws).enumerate() {
            println!("{tag}LOOKUP_ROUND {case} {i} {size} {draws}");
        }
        assert!(self.openings.next == OpeningReader::Done);
        for (i, o) in self.openings.openings[..8].iter().enumerate() {
            println!(
                "{tag}LOOKUP_HELPER {case} {i} {} {} {} {} {} {}",
                o.field_key, o.draws, o.index_key, o.returned, o.observations, o.volume
            );
        }
        println!(
            "{tag}LOOKUP_SEAL {case} {} {} {}",
            self.openings.sources.len(),
            self.openings.claim_bytes,
            self.openings.sealed_parent
        );
        for (i, (o, claim)) in self.openings.openings[8..]
            .iter()
            .zip(&self.openings.sources)
            .enumerate()
        {
            println!(
                "{tag}LOOKUP_BATCH {case} {i} {} {} {} {} {} {} {} {}",
                claim.slot,
                claim.owner,
                o.field_key,
                o.draws,
                o.index_key,
                o.returned,
                o.observations,
                o.volume
            );
        }
        assert!(r.lookup_prepared > 0, "missing lookup reader");
        println!(
            "{tag}RADIX_LOOKUP {case} {} {} {} {}",
            r.lookup_requests, r.lookup_bindings, r.lookup_registry_start, r.lookup_prepared
        );
        println!(
            "{tag}RADIX_LINEAR {case} {} {} {} {} {} {} {} {} {} {} {} {} {} {}",
            r.start,
            r.shared,
            r.bound,
            r.assembled,
            r.linear,
            r.opening,
            r.challenges,
            r.openings,
            r.indices,
            r.sampler_count,
            r.sampler_volume,
            r.observations,
            r.volume,
            r.returned.expect("incomplete linear relation")
        );
    }
}

const ACCUMULATOR_LANE: &[u8] = b"accumulator independent lane challenges";
const ACCUMULATOR_FAMILIES: [usize; 7] = [13, 1, 3, 2, 1, 1, 1];
type SourceKey = (Digest512, pcs::matrix_weighted::Commitment<Digest512>);

#[derive(Default)]
struct AccumulatorStage {
    next: OpeningReader,
    parent: Vec<u8>,
    consumed: Vec<u8>,
    sources: Vec<SourceKey>,
    lanes: Vec<ComparisonOpening>,
    batches: Vec<ComparisonOpening>,
    reader: Option<u64>,
    start: usize,
    bound: usize,
}

impl AccumulatorStage {
    fn entry(&mut self) -> &mut ComparisonOpening {
        if let Some(batch) = self.batches.last_mut() {
            batch
        } else {
            self.lanes.last_mut().unwrap()
        }
    }
    fn start_reader(&mut self, id: u64, input: &[u8], inherited: Option<usize>) {
        let Some(inherited) = inherited else { return };
        if self.next == OpeningReader::Done {
            return;
        }
        match self.next {
            OpeningReader::Field => {
                let mut suffix = if self.lanes.is_empty() {
                    self.start = inherited;
                    let mut tail = &input[inherited..];
                    let payload =
                        take_lookup_message(&mut tail, b"packed accumulator canonical linkage v1");
                    let (shape, initial, last, sources): (
                        (usize, usize, usize),
                        Vec<F>,
                        Vec<F>,
                        Vec<SourceKey>,
                    ) = read(payload).unwrap();
                    assert_eq!(shape, (1024, 728, 1024));
                    assert_eq!((initial.len(), last.len(), sources.len()), (2048, 2048, 7));
                    self.sources = sources;
                    self.bound = input.len() - tail.len();
                    tail
                } else {
                    input
                        .strip_prefix(self.parent.as_slice())
                        .expect("accumulator lost its returned parent")
                };
                if self.batches.len() == 7 {
                    take_lookup_message(
                        &mut suffix,
                        b"packed canonical backend expected monomial product v1",
                    );
                    self.next = OpeningReader::Done;
                    self.parent = Vec::new();
                    return;
                }
                let (row, label, words) = if self.lanes.len() < 19 {
                    self.lanes.push(ComparisonOpening::default());
                    (self.lanes.last_mut().unwrap(), ACCUMULATOR_LANE, 4)
                } else {
                    let idx = self.batches.len();
                    let payload = take_lookup_message(&mut suffix, b"mw batched row-code v1");
                    let (context, root, queries, values): (
                        Digest512,
                        pcs::matrix_weighted::Commitment<Digest512>,
                        Vec<Vec<MatrixPair<F>>>,
                        Vec<Vec<F>>,
                    ) = read(payload).unwrap();
                    assert_eq!(context, self.sources[idx].0);
                    assert_eq!(root.root, self.sources[idx].1.root);
                    assert_eq!(queries.len(), ACCUMULATOR_FAMILIES[idx]);
                    assert_eq!(values.len(), queries.len());
                    assert!(
                        queries
                            .iter()
                            .all(|q| q.len() == 19 && q.iter().all(|p| p.validate(4).is_ok()))
                    );
                    assert!(values.iter().all(|v| v.len() == 4));
                    self.batches.push(ComparisonOpening::default());
                    (
                        self.batches.last_mut().unwrap(),
                        b"mw batch random linear test".as_slice(),
                        8192,
                    )
                };
                assert_eq!(field_request(suffix, label), Some(words));
                row.requested = words as usize;
                row.field_key = input.len();
                self.consumed.clear();
                self.parent = input.to_vec();
            }
            OpeningReader::Receipt => assert!(
                input.strip_prefix(b"HasteBoots consumed field bytes v1")
                    == Some(self.consumed.as_slice())
            ),
            OpeningReader::Columns => {
                assert!(input.starts_with(&self.parent));
                assert_eq!(column_request_bytes(input), 544 * 8);
                self.entry().index_key = input.len();
                self.parent = input.to_vec();
            }
            OpeningReader::Done => unreachable!(),
        }
        self.reader = Some(id);
        let row = self.entry();
        row.observations += 1;
        row.volume += 1 + input.len() as u128;
    }
    fn output(&mut self, id: u64, key: usize, offset: u128, bytes: &[u8]) {
        if self.reader != Some(id) {
            return;
        }
        let row = self.entry();
        row.observations += 1;
        row.volume += 1 + key as u128;
        match self.next {
            OpeningReader::Field => {
                assert_eq!(offset, self.consumed.len() as u128);
                let row = self.entry();
                row.draws += 1;
                row.accepted +=
                    usize::from(u64::from_le_bytes(bytes.try_into().unwrap()) < F::MODULUS_VALUE);
                if row.accepted == row.requested {
                    self.reader = None;
                    self.next = OpeningReader::Receipt;
                }
                self.consumed.extend_from_slice(bytes);
            }
            OpeningReader::Receipt => {
                assert_eq!((offset, bytes.len()), (0, 64));
                let mut receipt = (self.consumed.len() as u128).to_le_bytes().to_vec();
                receipt.extend_from_slice(bytes);
                let lane = self.batches.is_empty();
                append_frame(
                    &mut self.parent,
                    5,
                    if lane {
                        ACCUMULATOR_LANE
                    } else {
                        b"mw batch random linear test"
                    },
                    &receipt,
                );
                if lane {
                    self.entry().returned = self.parent.len();
                }
                self.next = if lane {
                    OpeningReader::Field
                } else {
                    OpeningReader::Columns
                };
                self.reader = None;
            }
            OpeningReader::Columns => {
                assert_eq!((offset, bytes.len()), (0, 544 * 8));
                append_frame(&mut self.parent, 3, b"mw atomic column block v5", bytes);
                self.entry().returned = self.parent.len();
                self.next = OpeningReader::Field;
                self.reader = None;
            }
            OpeningReader::Done => unreachable!(),
        }
    }
    fn report(&self, case: &str) {
        if self.lanes.is_empty() {
            return;
        }
        assert!(self.next == OpeningReader::Done);
        println!(
            "HB_ACCUMULATOR {case} {} {} {}",
            self.start,
            self.bound,
            self.batches.last().unwrap().returned
        );
        for (i, x) in self.lanes.iter().enumerate() {
            println!(
                "HB_ACCUMULATOR_LANE {case} {i} {} {} {} {} {}",
                x.field_key, x.draws, x.returned, x.observations, x.volume
            );
        }
        for (i, x) in self.batches.iter().enumerate() {
            println!(
                "HB_ACCUMULATOR_BATCH {case} {i} {} {} {} {} {} {} {}",
                ACCUMULATOR_FAMILIES[i],
                x.field_key,
                x.draws,
                x.index_key,
                x.returned,
                x.observations,
                x.volume
            );
        }
    }
}

#[derive(Default)]
struct SwitchInput {
    lanes: usize,
    bound: usize,
    known: usize,
    context: Option<SourceKey>,
    opening: Option<usize>,
    returned: Option<usize>,
}

impl SwitchInput {
    fn reader(&mut self, input: &[u8], parent: usize) {
        if self.returned.is_some() {
            return;
        }
        if let Some(count) = field_request(input, b"canonical key-switch public input challenges") {
            assert_eq!(count, 4);
            if self.lanes == 0 {
                let mut tail = &input[parent..];
                assert!(
                    take_lookup_message(
                        &mut tail,
                        b"canonical shared-comparison final key switch v1"
                    )
                    .is_empty()
                );
                let binding = take_lookup_message(
                    &mut tail,
                    b"packed canonical backend original key switch v1",
                );
                let (key, degree, contexts, acc, a, _b, coefficients, evaluations, root): (
                    (
                        (usize, usize, u32, usize),
                        Digest512,
                        Vec<pcs::matrix_weighted::Commitment<Digest512>>,
                    ),
                    usize,
                    Vec<Digest512>,
                    Vec<F>,
                    Vec<F>,
                    F,
                    Vec<pcs::matrix_weighted::Commitment<Digest512>>,
                    Vec<pcs::matrix_weighted::Commitment<Digest512>>,
                    pcs::matrix_weighted::Commitment<Digest512>,
                ) = read(binding).unwrap();
                assert_eq!(
                    (key.0, key.2.len(), degree, contexts.len()),
                    ((1024, 728, 5, 1), 13, 3, 6)
                );
                assert_eq!(key.1, contexts[2]);
                assert_eq!(
                    (acc.len(), a.len(), coefficients.len(), evaluations.len()),
                    (2048, 728, 14, 14)
                );
                self.bound = input.len() - tail.len();
                let known = take_lookup_message(&mut tail, b"canonical key-switch known input v1");
                let (context, observed, words): (
                    Digest512,
                    pcs::matrix_weighted::Commitment<Digest512>,
                    Vec<F>,
                ) = read(known).unwrap();
                assert_eq!((context, observed.root), (contexts[3], root.root));
                assert_eq!(words.len(), 2048);
                for (j, word) in words.iter().enumerate() {
                    assert_eq!(*word, -acc[j % 1024]);
                }
                self.known = input.len() - tail.len();
                self.context = Some((context, root));
            }
            self.lanes += 1;
            assert!(self.lanes <= 9);
        } else if let Some(count) = field_request(input, b"mw random linear test") {
            assert_eq!((self.lanes, count), (9, 256));
            let row_code = b"mw brakedown row-code v2";
            let suffix = &input[self.known..];
            let frame = message_frame(suffix, row_code);
            let mut tail = &suffix[frame.start..];
            let context: Digest512 = read(take_lookup_message(&mut tail, row_code)).unwrap();
            let (root, query, value): (
                pcs::matrix_weighted::Commitment<Digest512>,
                Vec<MatrixPair<F>>,
                Vec<F>,
            ) = read(take_lookup_message(&mut tail, b"mw commitment and query")).unwrap();
            let expected = self.context.as_ref().unwrap();
            assert_eq!((context, root.root), (expected.0, expected.1.root));
            assert_eq!((query.len(), value.len()), (9, 4));
            assert!(query.iter().all(|pair| pair.validate(4).is_ok()));
            assert!(self.opening.replace(input.len()).is_none());
        } else if let Some(count) = field_request(input, b"packed NTT atomic row points v2") {
            assert_eq!((self.lanes, count), (9, 4));
            let start =
                self.known + message_frame(&input[self.known..], b"packed tensor NTT v2").start;
            assert!(start > self.opening.unwrap());
            self.returned = Some(start);
        }
    }
}

#[derive(Default)]
struct KeyProductStage {
    sources: Vec<SourceKey>,
    values: Vec<Vec<F>>,
    query: Option<Vec<MatrixPair<F>>>,
    challenges: usize,
    bound: usize,
    terminal: usize,
    openings: usize,
    indices: usize,
    next_parent: usize,
    index: Option<(u64, usize)>,
    last_parent: Option<Vec<u8>>,
    reached_radix: bool,
}

impl KeyProductStage {
    fn start(&mut self, reader: u64, input: &[u8], parent: usize) {
        if self.reached_radix {
            return;
        }
        if self.indices == 27 && self.index.is_none() {
            let expected = self.last_parent.take().unwrap();
            assert!(input.starts_with(&expected));
            assert_eq!(expected.len(), self.next_parent);
            assert_eq!(
                message_frame(
                    &input[expected.len()..],
                    b"packed canonical shared radix decomposition v1"
                )
                .start,
                0
            );
            assert_eq!(
                field_request(input, b"packed linear independent challenges"),
                Some(4)
            );
            self.reached_radix = true;
            return;
        }
        if input.starts_with(b"HasteBoots consumed field bytes v1") {
            return;
        }
        if self.challenges < 10 {
            let (label, words): (&[u8], u64) = match self.challenges {
                0 => (b"packed zero atomic equality v4", 32),
                1 => (b"packed zero atomic first coins v4", 20),
                _ => (b"packed independent challenges", 4),
            };
            assert_eq!(field_request(input, label), Some(words));
            if self.challenges == 0 {
                let mut tail = &input[parent..];
                let frame =
                    take_lookup_message(&mut tail, b"HasteBoots canonical packed relation v2");
                let (shape, contexts, roots): (
                    (usize, usize, usize, Vec<(F, Vec<usize>)>),
                    Vec<Digest512>,
                    Vec<pcs::matrix_weighted::Commitment<Digest512>>,
                ) = read(frame).unwrap();
                assert_eq!(
                    (
                        shape.0,
                        shape.1,
                        shape.2,
                        shape.3.len(),
                        contexts.len(),
                        roots.len()
                    ),
                    (9, 4, 27, 14, 27, 27)
                );
                for (digit, term) in shape.3[..13].iter().enumerate() {
                    assert_eq!(term, &(F::new(1), vec![2 * digit, 2 * digit + 1]));
                }
                assert_eq!(shape.3[13], (-F::new(1), vec![26]));
                self.sources = contexts.into_iter().zip(roots).collect();
                self.bound = input.len() - tail.len();
            }
            self.challenges += 1;
        } else if let Some(words) = field_request(input, b"mw random linear test") {
            assert_eq!((self.openings, words), (self.indices, 256));
            let mut tail = if self.openings == 0 {
                let frames = &input[self.bound..];
                let frame = message_frame(frames, b"packed relation terminal values");
                let mut tail = &frames[frame.start..];
                self.values = read(take_lookup_message(
                    &mut tail,
                    b"packed relation terminal values",
                ))
                .unwrap();
                assert_eq!(self.values.len(), 27);
                assert!(self.values.iter().all(|v| v.len() == 4));
                self.terminal = input.len() - tail.len();
                tail
            } else {
                &input[self.next_parent..]
            };
            let context: Digest512 =
                read(take_lookup_message(&mut tail, b"mw brakedown row-code v2")).unwrap();
            let (root, query, value): (
                pcs::matrix_weighted::Commitment<Digest512>,
                Vec<MatrixPair<F>>,
                Vec<F>,
            ) = read(take_lookup_message(&mut tail, b"mw commitment and query")).unwrap();
            let source = &self.sources[self.openings];
            assert_eq!((source.0, source.1.root), (context, root.root));
            assert_eq!(self.values[self.openings], value);
            if let Some(shared) = &self.query {
                assert_eq!(&query, shared);
            } else {
                assert_eq!(query.len(), 9);
                assert!(query.iter().all(|p| p.validate(4).is_ok()));
                self.query = Some(query);
            }
            self.openings += 1;
        } else {
            let bytes = column_request_bytes(input);
            self.indices += 1;
            assert_eq!(self.indices, self.openings);
            assert!(self.index.replace((reader, bytes)).is_none());
            if self.indices == 27 {
                self.last_parent = Some(input.to_vec());
            }
        }
    }

    fn output(&mut self, reader: u64, key_bytes: usize, offset: u128, bytes: &[u8]) {
        if let Some((id, expected)) = self.index.take() {
            assert_eq!((reader, offset, bytes.len()), (id, 0, expected));
            let label = b"mw atomic column block v5";
            self.next_parent = key_bytes + 17 + label.len() + bytes.len();
            if let Some(parent) = &mut self.last_parent {
                append_frame(parent, 3, label, bytes);
            }
        }
    }
}

fn meter_transcript(case: &str, children: usize, verify: impl FnOnce() -> bool) -> bool {
    use helper::classical_transcript::audit::{
        ReaderEvent, ResourceEvent, observe_with_reader_events,
    };
    use std::{
        collections::HashMap,
        sync::{Arc, Mutex},
    };

    struct OpeningField {
        kind: usize,
        requested: u64,
        draws: u64,
        accepted: u64,
    }

    #[derive(Default)]
    struct Meter {
        input_lengths: HashMap<u64, usize>,
        fields: HashMap<u64, OpeningField>,
        observations: u64,
        volume: u128,
        output_reads: u64,
        ntt: NttSampling,
        stage: NttStage,
        halves: [RadixComparison; 2],
        accumulator: AccumulatorStage,
        radix_start: Option<(u64, u128)>,
        radix_end: Option<(u64, u128)>,
        accumulator_end: Option<(u64, u128)>,
        monomial_end: Option<(u64, u128, usize)>,
        switch: SwitchInput,
        switch_end: Option<(u64, u128)>,
        final_ntt: NttStage,
        product_start: Option<(u64, u128)>,
        product: KeyProductStage,
        product_end: Option<(u64, u128)>,
        final_linear: RadixLinear,
        final_linear_end: Option<(u64, u128)>,
        final_fork: LookupFork,
        final_collector: LookupCollector,
        final_prelude_end: Option<(u64, u128)>,
        final_body: LookupBody,
        final_body_end: Option<(u64, u128)>,
        final_openings: ComparisonOpenings,
        extraction_start: Option<(u64, u128)>,
    }
    let meter = Arc::new(Mutex::new(Meter::default()));
    let resources = Arc::clone(&meter);
    let events = Arc::clone(&meter);
    let guard = observe_with_reader_events(
        move |event| {
            if matches!(event, ResourceEvent::XofOutput { .. }) {
                resources.lock().unwrap().output_reads += 1;
            }
        },
        move |event| {
            let mut m = events.lock().unwrap();
            let length = match event {
                ReaderEvent::Start { reader, input } => {
                    assert!(m.input_lengths.insert(reader, input.len()).is_none());
                    m.ntt.start(input);
                    m.stage.start(reader, input, children);
                    let mut inherited = m.stage.returned_bytes;
                    for (half, trace) in m.halves.iter_mut().enumerate() {
                        trace.start(half, reader, input, inherited, children + 1);
                        inherited = trace.returned();
                    }
                    m.accumulator.start_reader(reader, input, inherited);
                    if m.radix_start.is_none() && m.halves[0].radix.challenges > 0 {
                        m.radix_start = Some((m.observations, m.volume));
                    }
                    if m.radix_end.is_none() && m.halves[1].returned().is_some() {
                        m.radix_end = Some((m.observations, m.volume));
                    }
                    if m.accumulator_end.is_none() && m.accumulator.next == OpeningReader::Done {
                        m.accumulator_end = Some((m.observations, m.volume));
                    }
                    if m.accumulator_end.is_some()
                        && m.monomial_end.is_none()
                        && field_request(input, b"canonical key-switch public input challenges")
                            == Some(4)
                    {
                        let inherited = m.accumulator.batches.last().unwrap().returned;
                        let frames = &input[inherited..];
                        let binding = message_frame(
                            frames,
                            b"packed canonical backend expected monomial product v1",
                        );
                        let roots = message_frame(frames, b"public canonical monomial NTT roots");
                        let end = message_frame(
                            frames,
                            b"canonical shared-comparison final key switch v1",
                        );
                        assert_eq!(binding.start, 0);
                        assert_eq!(roots.start, binding.end);
                        assert!(roots.end < end.start);
                        m.monomial_end = Some((m.observations, m.volume, inherited + end.start));
                    }
                    if let Some((_, _, parent)) = m.monomial_end {
                        m.switch.reader(input, parent);
                        if m.switch.returned.is_some() && m.switch_end.is_none() {
                            m.switch_end = Some((m.observations, m.volume));
                        }
                    }
                    if m.switch_end.is_some() {
                        if m.final_ntt.pending_parent.is_some()
                            && m.final_ntt.returned_bytes.is_some()
                        {
                            let end = m.final_ntt.returned_bytes.unwrap();
                            let binding = message_frame(
                                &input[end..],
                                b"HasteBoots canonical packed relation v2",
                            );
                            assert_eq!(binding.start, 0);
                            m.product_start = Some((m.observations, m.volume));
                        }
                        m.final_ntt.start(reader, input, 14);
                    }
                    if m.product_start.is_some() && m.product_end.is_none() {
                        let parent = m.final_ntt.returned_bytes.unwrap();
                        m.product.start(reader, input, parent);
                        if m.product.reached_radix {
                            m.product_end = Some((m.observations, m.volume));
                        }
                    }
                    if m.product_end.is_some() && m.final_linear_end.is_none() {
                        let parent = m.product.next_parent;
                        m.final_linear.start_reader(reader, input, Some(parent), 28);
                        if m.final_linear.lookup_prepared > 0 {
                            m.final_linear_end = Some((m.observations, m.volume));
                        }
                    }
                    if m.final_linear_end.is_some() && m.final_prelude_end.is_none() {
                        let prepared = m.final_linear.lookup_prepared;
                        m.final_fork.start(reader, input, prepared, 13, 64);
                        if m.final_fork.next == ForkReader::Done {
                            m.final_collector.start(reader, input, 13);
                            if m.final_collector.returned.is_some() {
                                m.final_prelude_end = Some((m.observations, m.volume));
                            }
                        }
                    }
                    if m.final_prelude_end.is_some() && m.final_body_end.is_none() {
                        let entry = m.final_collector.returned.unwrap();
                        let meter = &mut *m;
                        meter.final_body.start(
                            reader,
                            input,
                            entry,
                            &mut meter.final_fork,
                            FINAL_COMPARISON,
                        );
                        if meter.final_body.next == BodyReader::Done {
                            meter.final_body_end = Some((meter.observations, meter.volume));
                        }
                    }
                    if m.final_body_end.is_some() && m.extraction_start.is_none() {
                        let meter = &mut *m;
                        meter.final_openings.start(
                            reader,
                            input,
                            meter.final_linear.lookup_registry_start,
                            &meter.final_body.source_values,
                            2,
                        );
                        if meter.final_openings.next == OpeningReader::Done {
                            meter.extraction_start = Some((meter.observations, meter.volume));
                        }
                    }
                    if let Some((kind, count)) = opening_field(input) {
                        m.fields.insert(
                            reader,
                            OpeningField {
                                kind,
                                requested: count,
                                draws: 0,
                                accepted: 0,
                            },
                        );
                    }
                    input.len()
                }
                ReaderEvent::Output {
                    reader,
                    offset,
                    bytes,
                } => {
                    m.ntt.output(offset, bytes);
                    let length = m.input_lengths[&reader];
                    for trace in &mut m.halves {
                        trace.output(reader, length, offset, bytes);
                    }
                    m.stage.output(reader, length, offset, bytes);
                    m.final_ntt.output(reader, length, offset, bytes);
                    m.product.output(reader, length, offset, bytes);
                    m.final_linear.output(reader, length, offset, bytes);
                    m.final_fork.output(reader, length, offset, bytes);
                    m.final_collector.output(reader, length, offset, bytes);
                    let meter = &mut *m;
                    meter.final_body.output(
                        reader,
                        length,
                        offset,
                        bytes,
                        &meter.final_fork.checkpoint_digest,
                        FINAL_COMPARISON,
                    );
                    m.final_openings.output(reader, length, offset, bytes);
                    m.accumulator.output(reader, length, offset, bytes);
                    if let Some(field) = m.fields.get_mut(&reader) {
                        assert_eq!(offset, 8 * u128::from(field.draws));
                        let word = u64::from_le_bytes(
                            bytes
                                .try_into()
                                .expect("one canonical Goldilocks candidate"),
                        );
                        field.draws += 1;
                        field.accepted += u64::from(word < F::MODULUS_VALUE);
                    }
                    m.input_lengths[&reader]
                }
            };
            if m.ntt.active {
                m.ntt.observations += 1;
                m.ntt.volume += 1 + length as u128;
            }
            m.observations += 1;
            m.volume += 1 + length as u128;
        },
    )
    .unwrap();
    let accepted = verify();
    drop(guard);
    let m = meter.lock().unwrap();
    let readers = m.input_lengths.len();
    assert_eq!(m.observations, readers as u64 + m.output_reads);
    if case == "changed-key-source" {
        let stage = &m.final_openings;
        assert!(!accepted && m.extraction_start.is_none() && stage.next == OpeningReader::Field);
        assert_eq!(stage.openings.len(), 13 + stage.sources.len());
        let (start, volume) = m.final_body_end.unwrap();
        assert!(stage.openings.last().unwrap().returned > 0);
        println!(
            "HB_KEY_SOURCE_REJECT {case} {readers} {} {} {} {}",
            m.observations,
            m.volume,
            m.observations - start,
            m.volume - volume
        );
        return accepted;
    }
    if case == "changed-key-terminal" {
        let body = &m.final_body;
        assert!(!accepted && m.final_body_end.is_none() && body.next == BodyReader::Checkpoint);
        let (start, start_volume) = m.final_prelude_end.unwrap();
        assert_eq!(
            (m.observations - start, m.volume - start_volume),
            (body.scalar_observations as u64, body.scalar_volume)
        );
        println!(
            "HB_KEY_BODY_REJECT {case} {readers} {} {} {} {}",
            m.observations, m.volume, body.scalar_observations, body.scalar_volume
        );
        return accepted;
    }
    if case == "changed-key-linear" {
        let linear = &m.final_linear;
        assert!(!accepted && m.final_linear_end.is_none() && linear.pending_parent.is_some());
        assert_eq!(
            (linear.challenges, linear.openings, linear.indices),
            (9, 28, 28)
        );
        let (start, volume) = m.product_end.unwrap();
        assert_eq!(
            (m.observations - start, m.volume - volume),
            (linear.observations as u64, linear.volume)
        );
        println!(
            "HB_KEY_LINEAR_REJECT {case} {readers} {} {} {} {}",
            m.observations, m.volume, linear.observations, linear.volume
        );
        return accepted;
    }
    if case == "changed-key-product" {
        assert!(!accepted && m.product_end.is_none() && m.product.last_parent.is_some());
        assert_eq!((m.product.openings, m.product.indices), (27, 27));
        let (count, volume) = m.product_start.unwrap();
        println!(
            "HB_KEY_PRODUCT_REJECT {case} {readers} {} {} {} {}",
            m.observations,
            m.volume,
            m.observations - count,
            m.volume - volume
        );
        return accepted;
    }
    if case == "changed-switch-ntt" {
        let stage = &m.final_ntt;
        assert!(!accepted && !stage.matched_next && m.product_start.is_none());
        assert_eq!((stage.rows, stage.indices), (14, 28));
        let (count, volume) = m.switch_end.unwrap();
        assert_eq!(m.observations - count, stage.observations as u64);
        assert_eq!(m.volume - volume, stage.volume);
        println!(
            "HB_SWITCH_NTT_REJECT {case} {readers} {} {} {} {}",
            m.observations, m.volume, stage.observations, stage.volume
        );
        return accepted;
    }
    if case == "changed-switch-input" {
        assert!(!accepted && m.switch_end.is_none() && m.switch.opening.is_some());
        let (count, volume, _) = m.monomial_end.unwrap();
        println!(
            "HB_SWITCH_INPUT_REJECT {case} {readers} {} {} {} {}",
            m.observations,
            m.volume,
            m.observations - count,
            m.volume - volume
        );
        return accepted;
    }
    if case == "changed-monomial" {
        assert!(!accepted && m.monomial_end.is_none());
        let (count, volume) = m
            .accumulator_end
            .expect("rejected before monomial verification");
        println!(
            "HB_MONOMIAL_REJECT {case} {readers} {} {} {} {}",
            m.observations,
            m.volume,
            m.observations - count,
            m.volume - volume
        );
        return accepted;
    }
    if case == "changed-accumulator" {
        assert!(!accepted && m.accumulator_end.is_none());
        let a = &m.accumulator;
        assert!(a.next == OpeningReader::Field && a.reader.is_none());
        assert_eq!(a.batches.len(), 7);
        let last = a.batches.last().unwrap();
        assert!(
            last.returned > last.index_key && last.index_key > 0 && last.returned == a.parent.len()
        );
        let (count, volume) = m.radix_end.unwrap();
        println!(
            "HB_ACCUMULATOR_REJECT {case} {readers} {} {} {} {}",
            m.observations,
            m.volume,
            m.observations - count,
            m.volume - volume
        );
        return accepted;
    }
    if case == "changed-source" {
        assert!(!accepted);
        assert!(m.radix_end.is_none());
        let stage = &m.halves[1].openings;
        assert!(stage.next == OpeningReader::Field && !stage.sources.is_empty());
        assert_eq!(stage.openings.len(), 8 + stage.sources.len());
        let last = stage.openings.last().unwrap();
        assert_eq!(last.returned, stage.parent.len());
        assert!(last.returned > last.index_key && last.index_key > 0);
        let (start_count, start_volume) = m.radix_start.unwrap();
        println!(
            "HB_RADIX_REJECT {case} {} {readers} {} {} {} {}",
            stage.sources.len(),
            m.observations,
            m.volume,
            m.observations - start_count,
            m.volume - start_volume
        );
        return accepted;
    }
    println!(
        "HB_TRANSCRIPT_METER {case} {readers} {} {}",
        m.observations, m.volume
    );
    if m.stage.rows > 0 {
        let s = &m.stage;
        assert_eq!(s.rows, children);
        assert!(s.matched_next, "missing radix reader for NTT handoff");
        println!(
            "HB_NTT_STAGE {case} {} {} {} {} {} {} {} {}",
            s.rows,
            s.compressions,
            s.batches,
            s.indices,
            s.readers,
            s.observations,
            s.volume,
            s.returned_bytes.expect("NTT stage stopped early")
        );
    }
    m.halves[0].report(case, "HB_");
    m.halves[1].report(case, "HB_SECOND_");
    m.accumulator.report(case);
    if let Some((count, volume)) = m.radix_end {
        let (end_count, end_volume) = m.accumulator_end.expect("missing monomial handoff");
        println!(
            "HB_ACCUMULATOR_TOTAL {case} {} {}",
            end_count - count,
            end_volume - volume
        );
    }

    if let Some((count, volume)) = m.accumulator_end {
        let (end_count, end_volume, parent) = m.monomial_end.expect("missing key-switch handoff");
        println!(
            "HB_MONOMIAL_TOTAL {case} {} {} {parent}",
            end_count - count,
            end_volume - volume
        );
    }

    if let Some((count, volume, parent)) = m.monomial_end {
        let (end_count, end_volume) = m.switch_end.expect("missing first final NTT reader");
        println!(
            "HB_SWITCH_INPUT_TOTAL {case} {parent} {} {} {} {} {} {} {}",
            m.switch.bound,
            m.switch.known,
            m.switch.lanes,
            m.switch.opening.unwrap(),
            m.switch.returned.unwrap(),
            end_count - count,
            end_volume - volume
        );
    }

    if let Some((count, volume)) = m.switch_end {
        let stage = &m.final_ntt;
        assert!(stage.matched_next);
        let (next_count, next_volume) = m.product_start.expect("missing product input");
        assert_eq!(next_count - count, stage.observations as u64);
        assert_eq!(next_volume - volume, stage.volume);
        println!(
            "HB_SWITCH_NTT_TOTAL {case} {} {} {} {} {} {} {} {}",
            stage.rows,
            stage.compressions,
            stage.batches,
            stage.indices,
            stage.readers,
            stage.observations,
            stage.volume,
            stage.returned_bytes.unwrap()
        );
    }

    if let Some((count, volume)) = m.product_start {
        let stage = &m.product;
        let (end_count, end_volume) = m.product_end.expect("missing final radix handoff");
        println!(
            "HB_KEY_PRODUCT_TOTAL {case} {} {} {} {} {} {} {} {} {}",
            m.final_ntt.returned_bytes.unwrap(),
            stage.bound,
            stage.challenges,
            stage.terminal,
            stage.openings,
            stage.indices,
            stage.next_parent,
            end_count - count,
            end_volume - volume
        );
    }

    if let Some((start, volume)) = m.product_end {
        let linear = &m.final_linear;
        let (end, end_volume) = m
            .final_linear_end
            .expect("missing final comparison handoff");
        assert_eq!(
            (linear.challenges, linear.openings, linear.indices),
            (9, 28, 28)
        );
        assert_eq!(
            (end - start, end_volume - volume),
            (linear.observations as u64, linear.volume)
        );
        println!(
            "HB_KEY_LINEAR_TOTAL {case} {} {} {} {} {} {} {} {} {} {} {} {}",
            linear.start,
            linear.bound,
            linear.assembled,
            linear.linear,
            linear.opening,
            linear.challenges,
            linear.openings,
            linear.indices,
            linear.returned.unwrap(),
            linear.lookup_bindings,
            linear.observations,
            linear.volume
        );
    }

    if let Some((start, start_volume)) = m.final_linear_end {
        let (end, end_volume) = m
            .final_prelude_end
            .expect("missing final comparison scalar reader");
        let f = &m.final_fork;
        let c = &m.final_collector;
        assert_eq!(end - start, (f.observations + c.observations) as u64);
        assert_eq!(end_volume - start_volume, f.volume + c.volume);
        println!(
            "HB_KEY_PRELUDE_FORK {case} {} {} {} {} {} {} {} {}",
            m.final_linear.returned.unwrap(),
            m.final_linear.lookup_prepared,
            f.grouped,
            f.flattened,
            f.retained,
            f.child,
            f.observations,
            f.volume
        );
        println!(
            "HB_KEY_PRELUDE_COLLECTOR {case} {} {} {} {} {} {} {} {} {} {}",
            c.fields[0],
            c.fields[1],
            c.fields[2],
            c.draws[0],
            c.draws[1],
            c.draws[2],
            c.equality_words,
            c.returned.unwrap(),
            c.observations,
            c.volume
        );
    }

    if let Some((start, start_volume)) = m.final_prelude_end {
        let (end, end_volume) = m.final_body_end.expect("missing final helper opening");
        let b = &m.final_body;
        assert_eq!(
            end - start,
            (b.scalar_observations + b.close_observations) as u64
        );
        assert_eq!(end_volume - start_volume, b.scalar_volume + b.close_volume);
        println!(
            "HB_KEY_BODY_TOTAL {case} {} {} {} {} {} {} {} {} {} {} {} {}",
            b.statement,
            b.degrees.len(),
            b.packets.len(),
            b.packets.iter().max().unwrap(),
            b.draws.iter().sum::<usize>(),
            b.scalar_bytes,
            b.scalar_observations,
            b.scalar_volume,
            b.terminal,
            b.close_observations,
            b.close_volume,
            b.helper_parent
        );
    }

    if let Some((end, end_volume)) = m.extraction_start {
        let (start, start_volume) = m.final_body_end.unwrap();
        let stage = &m.final_openings;
        let helpers = &stage.openings[..13];
        let batches = &stage.openings[13..];
        assert_eq!(batches.len(), stage.sources.len());
        assert_eq!(
            end - start,
            stage
                .openings
                .iter()
                .map(|o| o.observations as u64)
                .sum::<u64>()
        );
        assert_eq!(
            end_volume - start_volume,
            stage.openings.iter().map(|o| o.volume).sum::<u128>()
        );
        println!(
            "HB_KEY_SOURCE_TOTAL {case} {} {} {} {} {} {} {} {} {} {} {}",
            helpers.len(),
            batches.len(),
            helpers.last().unwrap().returned,
            stage.claim_bytes,
            stage.sealed_parent,
            batches.last().unwrap().returned,
            helpers.iter().map(|o| o.observations).sum::<usize>(),
            helpers.iter().map(|o| o.volume).sum::<u128>(),
            batches.iter().map(|o| o.observations).sum::<usize>(),
            batches.iter().map(|o| o.volume).sum::<u128>(),
            end - start
        );
    }

    if let Some((start_count, start_volume)) = m.radix_start {
        let (end_count, end_volume) = m.radix_end.expect("missing accumulator handoff");
        println!(
            "HB_RADIX_PAIR {case} {} {}",
            end_count - start_count,
            end_volume - start_volume
        );
    }
    if !m.ntt.records.is_empty() {
        assert!(
            !m.ntt.active,
            "first NTT sampling did not reach its PCS opening"
        );
        println!(
            "HB_NTT_SAMPLING {case} {} {} {} {} {}",
            m.ntt.parent, m.ntt.bound, m.ntt.folded, m.ntt.observations, m.ntt.volume
        );
        for (i, r) in m.ntt.records.iter().enumerate() {
            assert_eq!(r.accepted, r.requested);
            println!(
                "HB_NTT_PHASE {case} {i} {} {} {} {}",
                r.requested, r.key_bytes, r.receipt_bytes, r.draws
            );
        }
    }
    // Group recorded readers by the count in their wire descriptor. A maximum
    // per reader allows the manifest checker to test the Lean retry bound.
    #[derive(Default)]
    struct Counts {
        readers: u64,
        draws: u64,
        max_draws: u64,
    }
    let mut groups = std::collections::BTreeMap::<(usize, u64), Counts>::new();
    for field in m.fields.values() {
        assert_eq!(
            field.accepted, field.requested,
            "incomplete native opening field request"
        );
        let counts = groups.entry((field.kind, field.requested)).or_default();
        counts.readers += 1;
        counts.draws += field.draws;
        counts.max_draws = counts.max_draws.max(field.draws);
    }
    for ((kind, requested), counts) in groups {
        let name = ["single", "batch"][kind];
        println!(
            "HB_OPENING_FIELDS {case} {name} {requested} {} {} {}",
            counts.readers, counts.draws, counts.max_draws
        );
    }
    accepted
}

// A zero-filled prefix seeds empty native vectors. Populate distinct fields so a
// field-order regression in the Lean decoder can be detected on a small input.
fn wire_sample() -> Vec<u8> {
    type Single = Opening<F, Digest512>;
    type Batch = BatchOpening<F, Digest512>;
    type Payload = pbs::canonical::shared::Proof<F, E, Digest512, Single, Batch>;
    let config = bincode::config::standard();
    let (mut p, _) = bincode::serde::decode_from_slice::<Payload, _>(&[0; 1024], config).unwrap();
    p.protocol_version = classical::PROTOCOL_VERSION;
    p.final_accumulator = vec![F::new(251), F::new(65536)];
    p.hadamard.zero.first = vec![vec![F::new(17)]];
    p.hadamard.values = vec![vec![F::new(31)]];
    let (mut ntt, _) = bincode::serde::decode_from_slice::<
        snarks::packed_ntt::CanonicalProof<F, Batch>,
        _,
    >(&[0; 64], config)
    .unwrap();
    ntt.coefficients = vec![vec![F::new(43)]];
    p.ntt.push(ntt);
    let mut radix = p.key_switch.decomposition.clone();
    radix.comparisons.multiplicities = vec![vec![F::new(53)]];
    p.decomposition.push(radix);
    p.accumulator.values = vec![vec![vec![F::new(67)]]];
    p.monomial.values = vec![vec![F::new(79)]];
    p.key_switch.input_opening.test = vec![F::new(83)];
    p.key_switch.decomposition.comparisons.source_values = vec![vec![F::new(97)]];
    p.key_switch.extraction.value = vec![F::new(u64::MAX)];
    let bytes = bincode::serde::encode_to_vec((Digest512([0x5a; 64]), p), config).unwrap();
    type Wrapped = classical::Proof<F, E, Single, Batch>;
    read::<Wrapped>(&bytes).unwrap();
    assert!(read::<Wrapped>(&bytes[..bytes.len() - 1]).is_err());
    assert!(read::<Wrapped>(&[bytes.as_slice(), &[0]].concat()).is_err());
    // Nonminimal bincode spelling of protocol version 12 after the digest.
    let overlong = [&bytes[..64], &[251, 12, 0], &bytes[65..]].concat();
    assert!(read::<Wrapped>(&overlong).is_err());
    bytes
}

fn main() {
    let dir = PathBuf::from(
        std::env::args_os()
            .nth(1)
            .expect("expected a fixture directory"),
    );
    if dir == Path::new("--wire-sample") {
        let path = std::env::args_os().nth(2).expect("expected output file");
        fs::write(path, wire_sample()).unwrap();
        return;
    }
    let roles =
        [(19, 4, 9), (21, 3, 10), (9, 4, 4), (11, 3, 5)].map(|(num_vars, width, left)| Role {
            num_vars,
            width,
            queries: 544,
            left_vars: Some(left),
            block_width: Some(4),
        });
    let profile = ClassicalProfile::new_atomic_columns::<F, E>(Specification {
        backend: Backend::Brakedown,
        roles,
        blowup: 2,
        fragment_vars: None,
    })
    .unwrap();
    let encoding = bincode::config::standard();
    assert_eq!(
        bincode::serde::encode_to_vec(&profile, encoding).unwrap(),
        fs::read(dir.join("descriptor.bin")).unwrap()
    );
    let bundle = profile.brakedown_parameters::<F, E>().unwrap();
    let expected = {
        let mut seed = [0; 16];
        seed[..8].copy_from_slice(&42u64.to_le_bytes());
        let secret = SecretKeyPack::with_rng(
            *GOLDILOCKS_BINARY_128_BITS_PARAMETERS,
            Prg::from_seed(Block::from(seed)),
        );
        let key = Evaluator::new(&secret).public_evaluation_key();
        drop(secret);
        let public = Evaluator::from_public_evaluation_key(key);
        let cfg = pbs::Config::new::<F>(1024, 728, 8, 5, 1, 1).unwrap();
        classical::preprocess::<F, E, _, _>(
            &bundle,
            cfg,
            public.binary_bootstrap_key().unwrap(),
            public.rlwe_key_switching_key().unwrap().as_slice(),
            &mut StdRng::seed_from_u64(941),
        )
        .unwrap()
        .verifier()
    };
    let setup_path = std::env::args_os().nth(2).map(PathBuf::from)
        .unwrap_or_else(|| dir.join("setup.bin"));
    let setup_file = fs::read(setup_path).unwrap();
    let trusted_setup = entry::TrustedSetup::from_public_file(&expected, &setup_file).unwrap();
    let mut altered_setup = setup_file.clone();
    let last = altered_setup.last_mut().unwrap();
    *last ^= 1;
    assert!(entry::TrustedSetup::from_public_file(&expected, &altered_setup).is_err());
    altered_setup.pop();
    assert!(entry::TrustedSetup::from_public_file(&expected, &altered_setup).is_err());
    let statement_bytes = fs::read(dir.join("statement.bin")).unwrap();
    let [(left_a, left_b), (right_a, right_b), (output_a, output_b)] =
        entry::statement_fields(&statement_bytes).expect("invalid statement encoding");
    let mut statement = pbs::Statement {
        left_a: &left_a,
        left_b,
        right_a: &right_a,
        right_b,
        output_a: &output_a,
        output_b,
    };
    // Keep the native decoder and verifier on their normal entry points. Check
    // the specific rejection, since the sample also fails later proof checks.
    let reject = |s: &pbs::Statement<'_, F>, p: &WireProof, reason: &str| {
        let wire = bincode::serde::encode_to_vec(
            (
                s.left_a, s.left_b, s.right_a, s.right_b, s.output_a, s.output_b,
            ),
            encoding,
        )
        .unwrap();
        let (la, lb, ra, rb, oa, ob): (Vec<F>, F, Vec<F>, F, Vec<F>, F) = read(&wire).unwrap();
        let decoded = pbs::Statement {
            left_a: &la,
            left_b: lb,
            right_a: &ra,
            right_b: rb,
            output_a: &oa,
            output_b: ob,
        };
        let error = classical::verify::<F, E, _>(&bundle, &expected, &decoded, p).unwrap_err();
        assert_eq!(error.to_string(), format!("packed PBS: {reason}"));
    };
    let mut probe = wire_sample();
    probe[..64].copy_from_slice(&bundle.profile().id().0);
    probe[0] ^= 1;
    reject(
        &statement,
        &read(&probe).unwrap(),
        "classical verifier profile mismatch",
    );
    probe[0] ^= 1;
    probe[64] = 11;
    reject(
        &statement,
        &read(&probe).unwrap(),
        "unsupported canonical complete PBS protocol version",
    );
    probe[64] = 12;
    let parsed = read(&probe).unwrap();
    for short in [
        pbs::Statement {
            left_a: &left_a[..left_a.len() - 1],
            ..statement
        },
        pbs::Statement {
            right_a: &right_a[..right_a.len() - 1],
            ..statement
        },
        pbs::Statement {
            output_a: &output_a[..output_a.len() - 1],
            ..statement
        },
    ] {
        reject(&short, &parsed, "public ciphertext dimensions");
    }
    println!(
        "Checked native rejection of the profile, version and all three ciphertext dimensions."
    );
    type Payload = pbs::canonical::shared::Proof<
        F,
        E,
        Digest512,
        Opening<F, Digest512>,
        BatchOpening<F, Digest512>,
    >;
    let (id, sample): (Digest512, Payload) = read(&probe).unwrap();
    let root = pcs::matrix_weighted::Commitment {
        root: Digest512([0; 64]),
    };
    let dimensions = [17, 17, 2, 4, 2048, 17, 2];
    let encode_payload = |sizes: [usize; 7]| {
        let [co, ev, inputs, roots, words, ntt, radix] = sizes;
        let mut p = sample.clone();
        p.coefficients = vec![root.clone(); co];
        p.evaluations = (0..ev)
            .map(|i| pcs::matrix_weighted::Commitment {
                root: Digest512([i as u8 + 1; 64]),
            })
            .collect();
        p.decomposition_inputs = vec![root.clone(); inputs];
        p.accumulators = vec![root.clone(); roots];
        p.final_accumulator = vec![F::new(0); words];
        p.ntt = vec![sample.ntt[0].clone(); ntt];
        p.decomposition = vec![sample.decomposition[0].clone(); radix];
        p.hadamard.values = vec![vec![F::new(0); 4]; 33];
        p.hadamard.zero.first = vec![vec![F::new(0); 15]; 4];
        p.hadamard.openings = vec![p.key_switch.input_opening.clone(); 33];
        bincode::serde::encode_to_vec((&id, p), encoding).unwrap()
    };
    for changed in 0..5 {
        let mut sizes = dimensions;
        sizes[changed] -= 1;
        let wire = encode_payload(sizes);
        reject(&statement, &read(&wire).unwrap(), "canonical source or endpoint counts");
    }
    let role_digests = bundle.roles().each_ref().map(|role| {
        role.context_digest::<F, sha2::Sha512>().unwrap()
    });
    let validation_roles = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 2, 2, 2, 2, 0, 1, 2, 3, 0, 2];
    let binding_roles = [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 3];
    let expected_hashes: Vec<_> = validation_roles.into_iter().chain(validation_roles).chain(binding_roles)
        .map(|role| role_digests[role]).collect();
    let verify_count_rejection = |verify: Box<dyn FnOnce() + '_>| {
        let ((readers, parent), hashes) = capture_sha512(|| capture_zero(verify));
        assert!(readers.is_empty() && parent.is_none());
        assert_eq!(hashes, expected_hashes);
    };
    for (index, count) in [(5, 0), (5, 16), (5, 18), (5, 251), (6, 0), (6, 1), (6, 3), (6, 251)] {
        let mut sizes = dimensions;
        sizes[index] = count;
        let proof = encode_payload(sizes);
        let mut joined = statement_bytes.clone();
        joined.extend_from_slice(&proof);
        verify_count_rejection(Box::new(|| {
            let error = entry::verify_files(&bundle, &trusted_setup, &statement_bytes, proof)
                .unwrap_err();
            assert_eq!(error.to_string(), "packed PBS: child proof counts");
        }));
        verify_count_rejection(Box::new(|| {
            let error = entry::verify_joined(&bundle, &trusted_setup, joined).unwrap_err();
            assert_eq!(error.to_string(), "packed PBS: child proof counts");
        }));
    }
    println!("Both entrypoints rejected wrong child counts after 61 ordered context hashes and no transcript readers.");
    if std::env::args_os().nth(3).as_deref() == Some(std::ffi::OsStr::new("--child-count-audit")) {
        return;
    }

    let mut weaker = profile.specification().clone();
    weaker.roles[0].queries -= 1;
    let weaker = ClassicalProfile::new_atomic_columns::<F, E>(weaker)
        .unwrap()
        .brakedown_parameters::<F, E>()
        .unwrap();
    let error = entry::verify_files(&weaker, &trusted_setup, &statement_bytes, Vec::new()).unwrap_err();
    assert_eq!(error.to_string(), "verifier bundle differs from the calibrated profile");

    let shaped = encode_payload(dimensions);
    let (invalid_reads, invalid_parent) = capture_zero(|| {
        let mut trailing = shaped.clone();
        trailing.push(0);
        let proof_error = entry::verify_files(&bundle, &trusted_setup, &statement_bytes, trailing)
            .unwrap_err();
        assert_eq!(proof_error.to_string(), "invalid calibrated proof");
        let mut joined = statement_bytes.clone();
        joined.extend_from_slice(&shaped);
        joined.push(0);
        let joined_error = entry::verify_joined(&bundle, &trusted_setup, joined).unwrap_err();
        assert_eq!(joined_error.to_string(), "invalid calibrated proof");
        let statement_error =
            entry::verify_files(&bundle, &trusted_setup, &statement_bytes[1..], shaped.clone())
                .unwrap_err();
        assert_eq!(statement_error.to_string(), "invalid calibrated statement");
        let joined_error = entry::verify_joined(&bundle, &trusted_setup, vec![255]).unwrap_err();
        assert_eq!(joined_error.to_string(), "invalid calibrated statement");
    });
    assert!(invalid_reads.is_empty() && invalid_parent.is_none());
    let decoded = read(&shaped).unwrap();
    let mut core_error = None;
    let (history, core_parent) = capture_zero(|| {
        core_error = Some(
            classical::verify::<F, E, _>(&bundle, &expected, &statement, &decoded)
                .unwrap_err()
                .to_string(),
        );
    });
    let mut joined = statement_bytes.clone();
    joined.extend_from_slice(&shaped);
    let mut joined_history = None;
    for (is_joined, request) in [(false, shaped.clone()), (true, joined)] {
        let (readers, parent) = capture_zero(|| {
            let error = if is_joined {
                entry::verify_joined(&bundle, &trusted_setup, request)
            } else {
                entry::verify_files(&bundle, &trusted_setup, &statement_bytes, request)
            }
            .unwrap_err()
            .to_string();
            assert_eq!(Some(error), core_error);
        });
        assert_same_readers(&readers, &history);
        assert_eq!(parent, core_parent);
        if is_joined {
            joined_history = Some(readers);
        }
    }
    let history = joined_history.unwrap();
    let input = &history
        .first()
        .expect("the verifier must reach its first field challenge")
        .input;
    println!("Both entrypoints matched the core's {} SHAKE readers through rejection.", history.len());
    fs::write(dir.join("first-challenge.bin"), input).unwrap();
    write_readers(&dir.join("zerocheck-readers.bin"), input, &history);
    println!(
        "Captured {} SHAKE readers through native rejection.",
        history.len()
    );
    fs::write(dir.join("challenge-proof.bin"), &shaped).unwrap();
    let contexts: Vec<_> = bundle
        .roles()
        .iter()
        .map(|p| p.context_digest::<F, sha2::Sha512>().unwrap())
        .collect();
    fs::write(
        dir.join("role-contexts.bin"),
        bincode::serde::encode_to_vec(contexts, encoding).unwrap(),
    )
    .unwrap();
    println!(
        "Captured the native first challenge input ({} bytes).",
        input.len()
    );
    // Complete the zerocheck, pass the opening shape guard, then reject on
    // the sampled indices. This exposes the native loop parent before any
    // Merkle path is used.
    use pcs::utils::code::RowCode;
    let (profile_id, mut full_zero): (Digest512, Payload) = read(&shaped).unwrap();
    full_zero.hadamard.zero.rest.rounds = vec![vec![F::new(0); 22]; 18];
    let role = &bundle.roles()[0];
    let opening = &mut full_zero.hadamard.openings[0];
    opening.test = vec![F::new(0); role.width() * role.code().message_len()];
    opening.evaluation = opening.test.clone();
    opening.columns = vec![pcs::matrix_weighted::Column {
        values: vec![
            F::new(0);
            ((1 << role.left_vars()) * role.width()) * role.code().block_width()
        ],
        path: vec![
            Digest512([0; 64]);
            role.code().codeword_blocks().next_power_of_two().ilog2() as usize + 1
        ],
    }];
    let wire = bincode::serde::encode_to_vec((profile_id, full_zero), encoding).unwrap();
    let submitted = read(&wire).unwrap();
    let (completed, parent) = capture_serial_readers(true, || {
        reject(
            &statement,
            &submitted,
            "packed relation: matrix-weighted PCS: incorrect distinct column count",
        )
    });
    let mut joined = statement_bytes.clone();
    joined.extend_from_slice(&wire);
    let ((joined_readers, joined_parent), opening_hashes) = capture_sha512(|| {
        capture_serial_readers(true, || {
            let error = entry::verify_joined(&bundle, &trusted_setup, joined).unwrap_err();
            assert_eq!(
                error.to_string(),
                "packed PBS: packed relation: matrix-weighted PCS: incorrect distinct column count"
            );
        })
    });
    assert_same_readers(&joined_readers, &completed);
    assert_eq!(joined_parent, parent);
    let (completed, opening_readers) = joined_readers.split_at(
        joined_readers.iter().position(|reader| opening_field(&reader.input).is_some())
            .expect("missing first opening reader"),
    );
    let index_reader = opening_readers.last().expect("missing atomic column reader");
    assert_eq!(index_reader.offset, 544 * 8);
    let label = b"mw atomic column block v5";
    let label_frame = message_frame(&index_reader.input, b"index domain");
    let request = &index_reader.input[label_frame.end..];
    assert!(request.windows(label.len()).any(|window| window == label));
    let domain = role.code().codeword_blocks();
    assert!(domain.is_power_of_two());
    let bytes: Vec<_> = index_reader.chunks.iter().flatten().copied().collect();
    let distinct: std::collections::BTreeSet<_> = bytes.chunks_exact(8).map(|word| {
        u64::from_le_bytes(word.try_into().unwrap()) & ((domain as u64) - 1)
    }).collect();
    assert!(distinct.len() > 1);
    println!("Captured {} opening readers and {} distinct columns before rejection.",
        opening_readers.len(), distinct.len());
    let parent = joined_parent;
    let parent = parent.expect("zerocheck did not reach its first PCS field challenge");
    assert_eq!(
        completed.len(),
        40,
        "20 field readers and 20 receipt readers"
    );
    // Keep the opening transcript unchanged while supplying the right count
    // of deliberately unauthenticated columns. Give each column a distinct
    // leaf digest so the hash observer can recover its original slot.
    use sha2::Digest;
    let (profile_id, mut worker_probe): (Digest512, Payload) = read(&wire).unwrap();
    let columns = &mut worker_probe.hadamard.openings[0].columns;
    let template = columns[0].clone();
    columns.clear();
    let mut leaf_inputs = Vec::with_capacity(distinct.len());
    let mut leaf_digests = Vec::with_capacity(distinct.len());
    for slot in 0..distinct.len() {
        let mut column = template.clone();
        column.values[0] = F::new(slot as u64);
        let mut hasher = sha2::Sha512::new();
        let mut input = b"HasteBoots/mw-column/v1".to_vec();
        input.extend(bincode::serde::encode_to_vec(&column.values, encoding).unwrap());
        hasher.update(&input);
        let digest = Digest512(hasher.finalize().into());
        assert_ne!(digest, column.path[0]);
        assert!(!leaf_digests.contains(&digest));
        leaf_inputs.push(input);
        leaf_digests.push(digest);
        columns.push(column);
    }
    let worker_wire = bincode::serde::encode_to_vec((profile_id, worker_probe), encoding).unwrap();
    let mut worker_traces = Vec::new();
    for workers in [1, 4] {
        let pool = rayon::ThreadPoolBuilder::new().num_threads(workers).build().unwrap();
        let mut request = statement_bytes.clone();
        request.extend_from_slice(&worker_wire);
        let ((worker_readers, worker_parent), hashes) = capture_sha512(|| {
            pool.install(|| {
                capture_serial_readers(true, || {
                    let error = entry::verify_joined(&bundle, &trusted_setup, request).unwrap_err();
                    assert_eq!(
                        error.to_string(),
                        "packed PBS: packed relation: matrix-weighted PCS: invalid column authentication"
                    );
                })
            })
        });
        assert_same_readers(&worker_readers, &joined_readers);
        assert_eq!(worker_parent.as_deref(), Some(parent.as_slice()));
        let observed = hashes.strip_prefix(opening_hashes.as_slice()).expect("opening hash prefix changed");
        let slots: Vec<_> = observed.iter().map(|digest| {
            leaf_digests.iter().position(|expected| expected == digest)
                .expect("unexpected hash after the opening prefix")
        }).collect();
        let unique: std::collections::BTreeSet<_> = slots.iter().copied().collect();
        assert!(!slots.is_empty());
        assert_eq!(unique.len(), slots.len());
        if workers == 1 {
            assert_eq!(slots, [0]);
        }
        let trace: Vec<_> = slots.iter().zip(observed).map(|(&slot, digest)| {
            (slot, leaf_inputs[slot].as_slice(), *digest)
        }).collect();
        worker_traces.push((workers, trace));
        println!("With {workers} Rayon workers, authentication rejected after hashing slots {slots:?} of {}.",
            distinct.len());
    }
    fs::write(dir.join("opening-workers.bin"), bincode::serde::encode_to_vec(
        (distinct.len(), &template.path[0], worker_traces), encoding).unwrap()).unwrap();
    fs::write(dir.join("opening-proof.bin"), wire).unwrap();
    fs::write(dir.join("opening-parent.bin"), &parent).unwrap();
    write_readers(&dir.join("opening-zerocheck.bin"), &parent, completed);
    write_readers(&dir.join("opening-readers.bin"), &parent, opening_readers);
    println!(
        "Captured the {}-byte native opening parent after all 20 Hadamard challenges.",
        parent.len()
    );
    if std::env::args_os().nth(3).as_deref() == Some(std::ffi::OsStr::new("--entry-trace-audit")) {
        return;
    }
    let joined_request = |statement: &[u8]| {
        let mut file = fs::File::open(dir.join("proof.bin")).unwrap();
        let proof_len = usize::try_from(file.metadata().unwrap().len()).unwrap();
        let capacity = statement.len().checked_add(proof_len).unwrap();
        let mut request = Vec::with_capacity(capacity);
        request.extend_from_slice(statement);
        file.read_to_end(&mut request).unwrap();
        request
    };
    let mut sections = None;
    assert!(meter_transcript("archived", dimensions[5], || {
        sections = Some(entry::verify_joined(&bundle, &trusted_setup,
            joined_request(&statement_bytes)).unwrap());
        true
    }));
    let (relation_bytes, ntt_bytes) = sections.unwrap();
    statement.output_b += F::new(1);
    let altered = bincode::serde::encode_to_vec(
        (statement.left_a, statement.left_b, statement.right_a, statement.right_b,
         statement.output_a, statement.output_b), encoding,
    ).unwrap();
    assert!(!meter_transcript("altered", dimensions[5], || {
        entry::verify_joined(&bundle, &trusted_setup, joined_request(&altered)).is_ok()
    }));
    // The wrapper serializes as (profile ID, shared payload). Measure just the
    // coded bytes of each half and its linear and opening subproofs.
    let mut file =
        io::BufReader::with_capacity(1 << 20, fs::File::open(dir.join("proof.bin")).unwrap());
    let (_, payload): (Digest512, Payload) =
        bincode::serde::decode_from_std_read(&mut file, encoding).unwrap();
    assert_eq!(relation_bytes, bincode::serde::encode_into_std_write(&payload.hadamard, &mut io::sink(), encoding).unwrap());
    assert_eq!(ntt_bytes, bincode::serde::encode_into_std_write(&payload.ntt, &mut io::sink(), encoding).unwrap());
    assert_eq!(payload.decomposition.len(), 2);
    for (half, proof) in payload.decomposition.iter().enumerate() {
        let tag = ["HB_", "HB_SECOND_"][half];
        let total =
            bincode::serde::encode_into_std_write(proof, &mut io::sink(), encoding).unwrap();
        println!("{tag}RADIX_ENCODED {total}");
        let bytes = bincode::serde::encode_into_std_write(&proof.linear, &mut io::sink(), encoding)
            .unwrap();
        println!("{tag}RADIX_PROOF {bytes}");
        for (i, opening) in proof.comparisons.helper_openings.iter().enumerate() {
            let size =
                bincode::serde::encode_into_std_write(opening, &mut io::sink(), encoding).unwrap();
            println!("{tag}LOOKUP_HELPER_PROOF {i} {size}");
        }
        for (i, opening) in proof.comparisons.source_opening.openings.iter().enumerate() {
            let bytes =
                bincode::serde::encode_into_std_write(opening, &mut io::sink(), encoding).unwrap();
            println!("{tag}LOOKUP_BATCH_PROOF {i} {bytes}");
        }
    }
    for (i, (values, opening)) in payload
        .accumulator
        .values
        .iter()
        .zip(&payload.accumulator.openings)
        .enumerate()
    {
        let encoded =
            bincode::serde::encode_into_std_write(opening, &mut io::sink(), encoding).unwrap();
        println!("HB_ACCUMULATOR_PROOF {i} {} {encoded}", values.len());
    }
    // Change one bit in each of two independent authentication paths, one packet at a time.
    // Locate the byte from the typed suffix and check its original digest before altering the stream.
    let comparison = &payload.decomposition[1].comparisons;
    let digest = comparison
        .source_opening
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let tail = bincode::serde::encode_into_std_write(
        (
            &comparison.helper_openings,
            &payload.accumulator,
            &payload.monomial,
            &payload.key_switch,
        ),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    let accumulator_digest = payload
        .accumulator
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let accumulator_tail = bincode::serde::encode_into_std_write(
        (&payload.monomial, &payload.key_switch),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    let monomial = &payload.monomial;
    assert_eq!(monomial.ntt.len(), 2);
    assert_eq!(monomial.openings.len(), 2);
    let encoded =
        |value| bincode::serde::encode_into_std_write(value, &mut io::sink(), encoding).unwrap();
    let ntt_bytes: usize = monomial.ntt.iter().map(encoded).sum();
    let rows: usize = monomial
        .values
        .iter()
        .map(|r| bincode::serde::encode_into_std_write(r, &mut io::sink(), encoding).unwrap())
        .sum();
    let openings: usize = monomial
        .openings
        .iter()
        .map(|p| bincode::serde::encode_into_std_write(p, &mut io::sink(), encoding).unwrap())
        .sum();
    let product =
        bincode::serde::encode_into_std_write(&monomial.product, &mut io::sink(), encoding)
            .unwrap();
    println!("HB_MONOMIAL_PROOF {ntt_bytes} {product} {rows} {openings}");
    let monomial_digest = monomial
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let monomial_tail =
        bincode::serde::encode_into_std_write(&payload.key_switch, &mut io::sink(), encoding)
            .unwrap();
    let switch = &payload.key_switch;
    let switch_bytes =
        bincode::serde::encode_into_std_write(&switch.input_opening, &mut io::sink(), encoding)
            .unwrap();
    let switch_digest = switch
        .input_opening
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let switch_tail = bincode::serde::encode_into_std_write(
        (
            &switch.ntt,
            &switch.product,
            &switch.decomposition,
            &switch.extraction,
        ),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    println!("HB_SWITCH_INPUT_PROOF {switch_bytes}");
    let transform_bytes: usize = switch
        .ntt
        .iter()
        .map(|child| {
            bincode::serde::encode_into_std_write(child, &mut io::sink(), encoding).unwrap()
        })
        .sum();
    let transform_digest = switch
        .ntt
        .last()
        .unwrap()
        .evaluation_opening
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let transform_tail = bincode::serde::encode_into_std_write(
        (&switch.product, &switch.decomposition, &switch.extraction),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    println!("HB_SWITCH_NTT_PROOF {transform_bytes}");
    let product = &switch.product;
    let zero =
        bincode::serde::encode_into_std_write(&product.zero, &mut io::sink(), encoding).unwrap();
    let rows: usize = product
        .values
        .iter()
        .map(|v| bincode::serde::encode_into_std_write(v, &mut io::sink(), encoding).unwrap())
        .sum();
    let openings: usize = product
        .openings
        .iter()
        .map(|v| bincode::serde::encode_into_std_write(v, &mut io::sink(), encoding).unwrap())
        .sum();
    let product_digest = product
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let product_tail = bincode::serde::encode_into_std_write(
        (&switch.decomposition, &switch.extraction),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    println!("HB_KEY_PRODUCT_PROOF {zero} {rows} {openings}");
    let linear = &switch.decomposition.linear;
    assert_eq!(
        (
            switch.decomposition.borrow_commitments.len(),
            linear.openings.len()
        ),
        (14, 28)
    );
    let linear_bytes =
        bincode::serde::encode_into_std_write(linear, &mut io::sink(), encoding).unwrap();
    println!("HB_KEY_LINEAR_PROOF {linear_bytes}");
    let linear_digest = linear
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let linear_tail = bincode::serde::encode_into_std_write(
        (&switch.decomposition.comparisons, &switch.extraction),
        &mut io::sink(),
        encoding,
    )
    .unwrap();

    let cmp = &switch.decomposition.comparisons;
    let helper_values = bincode::serde::encode_to_vec(&cmp.helper_values, encoding).unwrap();
    let terminal_suffix: [u8; 64] = helper_values[helper_values.len() - 64..]
        .try_into()
        .unwrap();
    let terminal_tail = bincode::serde::encode_into_std_write(
        (
            &cmp.source_opening,
            &cmp.helper_openings,
            &switch.extraction,
        ),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    let source_digest = cmp
        .source_opening
        .openings
        .last()
        .unwrap()
        .columns
        .last()
        .unwrap()
        .path
        .last()
        .unwrap()
        .0;
    let source_tail = bincode::serde::encode_into_std_write(
        (&cmp.helper_openings, &switch.extraction),
        &mut io::sink(),
        encoding,
    )
    .unwrap();
    let helper_bytes: usize = cmp
        .helper_openings
        .iter()
        .map(|o| bincode::serde::encode_into_std_write(o, &mut io::sink(), encoding).unwrap())
        .sum();
    let batch_bytes: usize = cmp
        .source_opening
        .openings
        .iter()
        .map(|o| bincode::serde::encode_into_std_write(o, &mut io::sink(), encoding).unwrap())
        .sum();
    println!("HB_KEY_SOURCE_PROOF {helper_bytes} {batch_bytes}");
    drop(payload);
    let path = dir.join("proof.bin");
    statement.output_b = output_b;
    for (case, marker, expected_suffix, tail, error_suffix) in [
        (
            "changed-source",
            "HB_RADIX_CHANGED_BYTE",
            digest,
            tail,
            "invalid batch column authentication",
        ),
        (
            "changed-accumulator",
            "HB_ACCUMULATOR_CHANGED_BYTE",
            accumulator_digest,
            accumulator_tail,
            "invalid batch column authentication",
        ),
        (
            "changed-monomial",
            "HB_MONOMIAL_CHANGED_BYTE",
            monomial_digest,
            monomial_tail,
            "invalid column authentication",
        ),
        (
            "changed-switch-input",
            "HB_SWITCH_INPUT_CHANGED_BYTE",
            switch_digest,
            switch_tail,
            "invalid column authentication",
        ),
        (
            "changed-switch-ntt",
            "HB_SWITCH_NTT_CHANGED_BYTE",
            transform_digest,
            transform_tail,
            "invalid batch column authentication",
        ),
        (
            "changed-key-product",
            "HB_KEY_PRODUCT_CHANGED_BYTE",
            product_digest,
            product_tail,
            "invalid column authentication",
        ),
        (
            "changed-key-linear",
            "HB_KEY_LINEAR_CHANGED_BYTE",
            linear_digest,
            linear_tail,
            "invalid column authentication",
        ),
        (
            "changed-key-terminal",
            "HB_KEY_BODY_CHANGED_BYTE",
            terminal_suffix,
            terminal_tail,
            "shared lookup sum/helper terminal mismatch",
        ),
        (
            "changed-key-source",
            "HB_KEY_SOURCE_CHANGED_BYTE",
            source_digest,
            source_tail,
            "invalid batch column authentication",
        ),
    ] {
        let mut suffix = fs::File::open(&path).unwrap();
        let end = suffix
            .metadata()
            .unwrap()
            .len()
            .checked_sub(tail as u64)
            .unwrap();
        suffix
            .seek(SeekFrom::Start(end.checked_sub(64).unwrap()))
            .unwrap();
        let mut original = [0u8; 64];
        suffix.read_exact(&mut original).unwrap();
        assert_eq!(expected_suffix, original);
        let offset = end - 1;
        let changed = original[63] ^ 1;
        let prefix = fs::File::open(&path).unwrap().take(offset);
        let mut reader = io::BufReader::with_capacity(
            1 << 20,
            prefix.chain(io::Cursor::new([changed])).chain(suffix),
        );
        let changed_proof: WireProof =
            bincode::serde::decode_from_std_read(&mut reader, encoding).unwrap();
        assert!(reader.fill_buf().unwrap().is_empty());
        assert!(!meter_transcript(case, dimensions[5], || {
            let error =
                classical::verify::<F, E, _>(&bundle, &expected, &statement, &changed_proof)
                    .unwrap_err();
            assert!(error.to_string().ends_with(error_suffix), "{error}");
            false
        }));
        println!("{marker} {offset} {} {changed}", original[63]);
    }
    println!("Verified the archived proof in a fresh process and rejected the changed output.");
}

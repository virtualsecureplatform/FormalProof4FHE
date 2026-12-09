// Canonical bincode standard encoding of three (Vec<u64>, u64) ciphertexts.
fn word(input: &[u8], pos: usize) -> Option<(u64, usize)> {
    if pos >= input.len() {
        return None;
    }
    let tag = input[pos];
    let start = pos + 1;
    let (width, minimum) = match tag {
        0..=250 => return Some((u64::from(tag), start)),
        251 => (2, 251),
        252 => (4, 1 << 16),
        253 => (8, 1 << 32),
        _ => return None,
    };
    if width > input.len() - start {
        return None;
    }
    let lo = u16::from_le_bytes([input[start], input[start + 1]]);
    let value = match width {
        2 => u64::from(lo),
        4 => u64::from(u32::from_le_bytes([
            input[start],
            input[start + 1],
            input[start + 2],
            input[start + 3],
        ])),
        _ => u64::from_le_bytes([
            input[start],
            input[start + 1],
            input[start + 2],
            input[start + 3],
            input[start + 4],
            input[start + 5],
            input[start + 6],
            input[start + 7],
        ]),
    };
    if value >= minimum {
        Some((value, start + width))
    } else {
        None
    }
}

// Compare a serialized Goldilocks storage word, including unreduced values.
pub fn match_wire_word(input: &[u8], pos: usize, expected: u64) -> Option<usize> {
    let Some((actual, next)) = word(input, pos) else {
        return None;
    };
    if actual == expected { Some(next) } else { None }
}

// The calibrated public key uses three LWE masks of this dimension.
const MASK_WORDS: usize = 728;
type Ciphertext = ([u64; MASK_WORDS], u64);

fn ciphertext(input: &[u8], pos: usize) -> Option<(Ciphertext, usize)> {
    let Some((count, mut pos)) = word(input, pos) else {
        return None;
    };
    if count != MASK_WORDS as u64 || MASK_WORDS >= input.len() - pos {
        return None;
    }
    let mut mask = [0; MASK_WORDS];
    let mut index = 0;
    let mut failed = false;
    while index < MASK_WORDS && !failed {
        match word(input, pos) {
            Some((value, next)) => {
                mask[index] = value;
                index += 1;
                pos = next;
            }
            _ => failed = true,
        }
    }
    if failed {
        return None;
    }
    let Some((body, end)) = word(input, pos) else {
        return None;
    };
    Some(((mask, body), end))
}

// A joined request can use this cursor as the statement/proof boundary.
pub fn statement_prefix(input: &[u8]) -> Option<([Ciphertext; 3], usize)> {
    let Some((left, pos)) = ciphertext(input, 0) else {
        return None;
    };
    let Some((right, pos)) = ciphertext(input, pos) else {
        return None;
    };
    let Some((output, pos)) = ciphertext(input, pos) else {
        return None;
    };
    Some(([left, right, output], pos))
}

pub fn statement(input: &[u8]) -> Option<[Ciphertext; 3]> {
    let Some((fields, pos)) = statement_prefix(input) else {
        return None;
    };
    if pos == input.len() {
        Some(fields)
    } else {
        None
    }
}

pub fn joined_files(input: &[u8]) -> Option<(&[u8], &[u8])> {
    let Some((_, boundary)) = statement_prefix(input) else {
        return None;
    };
    if boundary <= input.len() {
        Some(input.split_at(boundary))
    } else {
        None
    }
}

// The complete-proof wrapper starts with 64 raw profile bytes and a bincode
// protocol version. The returned cursor starts the shared proof's source data.
pub fn proof_prefix(input: &[u8], profile: &[u8; 64], version: u32) -> Option<usize> {
    if input.len() < 64 {
        return None;
    }
    let mut index = 0;
    while index < 64 {
        if input[index] != profile[index] {
            return None;
        }
        index += 1;
    }
    let Some((found, next)) = word(input, 64) else {
        return None;
    };
    if found == u64::from(version) {
        Some(next)
    } else {
        None
    }
}

// Commitments serialize as raw 64-byte digests. Keep their byte range in the
// input, so scanning a vector does not allocate or copy its commitments.
fn roots_end(input: &[u8], pos: usize, expected: usize) -> Option<usize> {
    let Some((count, start)) = word(input, pos) else {
        return None;
    };
    if count != expected as u64 || start > input.len() || expected > (input.len() - start) / 64 {
        return None;
    }
    Some(start + expected * 64)
}

pub fn sources_end(input: &[u8], pos: usize) -> Option<usize> {
    let Some(pos) = roots_end(input, pos, 17) else {
        return None;
    };
    let Some(pos) = roots_end(input, pos, 17) else {
        return None;
    };
    let Some(pos) = roots_end(input, pos, 2) else {
        return None;
    };
    let Some(pos) = roots_end(input, pos, 4) else {
        return None;
    };
    let Some((count, mut pos)) = word(input, pos) else {
        return None;
    };
    if count != 2048 {
        return None;
    }
    let mut i = 0;
    while i < 2048 {
        let Some((_, next)) = word(input, pos) else {
            return None;
        };
        pos = next;
        i += 1;
    }
    Some(pos)
}

// The field types describe the pinned serde layout. Scanning a vector uses
// its element type, without constructing a Vec or reserving attacker-sized memory.
trait Scan {
    fn end(input: &[u8], pos: usize) -> Option<usize>;
}

impl Scan for u64 {
    fn end(input: &[u8], pos: usize) -> Option<usize> {
        let Some((_, next)) = word(input, pos) else {
            return None;
        };
        Some(next)
    }
}

impl Scan for [u8; 64] {
    fn end(input: &[u8], pos: usize) -> Option<usize> {
        if pos > input.len() || input.len() - pos < 64 {
            return None;
        }
        Some(pos + 64)
    }
}

impl<A: Scan, B: Scan> Scan for (A, B) {
    fn end(input: &[u8], pos: usize) -> Option<usize> {
        let Some(next) = A::end(input, pos) else {
            return None;
        };
        B::end(input, next)
    }
}

impl<A: Scan> Scan for Vec<A> {
    fn end(input: &[u8], pos: usize) -> Option<usize> {
        let Some((mut remaining, mut next)) = word(input, pos) else {
            return None;
        };
        while remaining > 0 {
            let Some(after) = A::end(input, next) else {
                return None;
            };
            next = after;
            remaining -= 1;
        }
        Some(next)
    }
}

type Row = Vec<u64>;
type Rows = Vec<Row>;
type Column = (Row, Vec<[u8; 64]>);
type Opening = (Row, (Row, Vec<Column>));
type Relation = ((Rows, Rows), (Rows, Vec<Opening>));

pub fn hadamard_end(input: &[u8], pos: usize) -> Option<usize> {
    Relation::end(input, pos)
}

type BatchOpening = (Row, (Rows, Vec<Column>));
type NttProof = (Rows, (Rows, (BatchOpening, BatchOpening)));

pub fn ntts_end(input: &[u8], pos: usize) -> Option<usize> {
    Vec::<NttProof>::end(input, pos)
}

pub fn ntt_children_start(input: &[u8], pos: usize, count: usize) -> Option<usize> {
    let Some((encoded, next)) = word(input, pos) else {
        return None;
    };
    if encoded == count as u64 {
        Some(next)
    } else {
        None
    }
}

// Match the folded tables, then the coefficient and evaluation openings.
pub fn match_ntt_child<E>(
    pos: usize,
    tables: impl FnOnce(usize) -> Result<usize, E>,
    coefficient: impl FnOnce(usize) -> Result<usize, E>,
    evaluation: impl FnOnce(usize) -> Result<usize, E>,
) -> Result<usize, E> {
    let pos = tables(pos)?;
    let pos = coefficient(pos)?;
    evaluation(pos)
}

pub fn match_ntt_children<E, F: FnMut(usize, usize) -> Result<usize, E>>(
    mut pos: usize,
    count: usize,
    mut check: F,
) -> Result<usize, E> {
    for index in 0..count {
        pos = check(index, pos)?;
    }
    Ok(pos)
}

// Read the length of a vector before applying the cursor check to its items.
pub fn match_wire_vector<E, F: FnMut(usize, usize) -> Result<usize, E>>(
    input: &[u8],
    pos: usize,
    len: usize,
    mismatch: E,
    check: F,
) -> Result<usize, E> {
    let Some(first) = match_wire_word(input, pos, len as u64) else {
        return Err(mismatch);
    };
    match_ntt_children(first, len, check)
}

// Match the live row lengths and storage words without buffering a wire image.
pub fn match_wire_table<T, F: Fn(&T) -> u64>(
    input: &[u8],
    pos: usize,
    table: &[Vec<T>],
    raw: F,
) -> Option<usize> {
    let matched = match_wire_vector(input, pos, table.len(), (), |r, pos| {
        let row: &[T] = &table[r];
        match_wire_vector(input, pos, row.len(), (), |i, pos| {
            match match_wire_word(input, pos, raw(&row[i])) {
                Some(next) => Ok(next),
                None => Err(()),
            }
        })
    });
    match matched {
        Ok(next) => Some(next),
        Err(()) => None,
    }
}

// Goldilocks extension elements carry a vector header and exactly three words.
struct Extension;

impl Scan for Extension {
    fn end(input: &[u8], pos: usize) -> Option<usize> {
        let Some((count, next)) = word(input, pos) else {
            return None;
        };
        if count != 3 {
            return None;
        }
        <(u64, (u64, u64))>::end(input, next)
    }
}

type Roots = Vec<[u8; 64]>;
type ScalarProof = Vec<Vec<Vec<Extension>>>;
type LookupTail = (Vec<Extension>, (Vec<BatchOpening>, Vec<Opening>));
type Lookup = (Rows, (Roots, (ScalarProof, (Rows, LookupTail))));
type Linear = (Rows, Vec<Opening>);
type Radix = (Roots, (Linear, Lookup));
type Accumulator = (Vec<Rows>, Vec<BatchOpening>);
type Zero = (Rows, Rows);
type Monomial = (Roots, (Vec<NttProof>, (Zero, (Rows, Vec<Opening>))));
type Extraction = (Zero, (Row, Opening));
type SwitchingTail = (Vec<NttProof>, (Relation, (Radix, Extraction)));
type Switching = (Roots, (Roots, ([u8; 64], (Opening, SwitchingTail))));

pub fn proof_tail(input: &[u8], pos: usize) -> bool {
    let Some(end) = <(Vec<Radix>, (Accumulator, (Monomial, Switching)))>::end(input, pos) else {
        return false;
    };
    end == input.len()
}

// Return the section boundaries used by the replay to cross-check serde.
pub fn proof(input: &[u8], profile: &[u8; 64], version: u32) -> Option<(usize, usize, usize)> {
    let Some(start) = proof_prefix(input, profile, version) else {
        return None;
    };
    let Some(relation) = sources_end(input, start) else {
        return None;
    };
    let Some(ntt) = hadamard_end(input, relation) else {
        return None;
    };
    let Some(radix) = ntts_end(input, ntt) else {
        return None;
    };
    if proof_tail(input, radix) {
        Some((relation, ntt, radix))
    } else {
        None
    }
}

// Compare a chunk emitted by the typed serializer against the submitted file.
// Only a successful comparison yields a new cursor.
pub fn match_chunk(input: &[u8], pos: usize, chunk: &[u8]) -> Option<usize> {
    if pos > input.len() || chunk.len() > input.len() - pos {
        return None;
    }
    let mut index = 0;
    while index < chunk.len() {
        if input[pos + index] != chunk[index] {
            return None;
        }
        index += 1;
    }
    Some(pos + chunk.len())
}

// Implement the cursor update used by the streaming serializer's Write sink.
pub fn match_write(input: &[u8], pos: &mut usize, chunk: &[u8]) -> Option<usize> {
    let Some(next) = match_chunk(input, *pos, chunk) else {
        return None;
    };
    *pos = next;
    Some(chunk.len())
}

pub fn matched_file(input: &[u8], pos: usize) -> bool {
    pos == input.len()
}

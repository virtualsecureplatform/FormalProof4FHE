use std::error::Error;
use std::io::Read;

mod extracted {
    #![allow(warnings)]
    include!(env!("HASTEBOOTS_EXTRACTED_STATEMENT"));
}

fn number(input: &mut &[u8]) -> Result<usize, Box<dyn Error>> {
    let mut bytes = [0; 8];
    input.read_exact(&mut bytes)?;
    Ok(usize::try_from(u64::from_le_bytes(bytes))?)
}

fn words(input: &mut &[u8]) -> Result<Vec<u64>, Box<dyn Error>> {
    let len = number(input)?
        .checked_mul(8)
        .ok_or("operand byte count overflow")?;
    let (data, rest) = input
        .split_at_checked(len)
        .ok_or("truncated batch operand")?;
    *input = rest;
    Ok(data
        .chunks_exact(8)
        .map(|word| u64::from_le_bytes(word.try_into().unwrap()))
        .collect())
}

fn groups(input: &mut &[u8]) -> Result<Vec<Vec<u64>>, Box<dyn Error>> {
    let len = number(input)?;
    if len > input.len() / 8 {
        return Err("truncated batch operand groups".into());
    }
    (0..len).map(|_| words(input)).collect()
}

#[cfg(batch_column_authentication)]
fn digest(input: &mut &[u8]) -> Result<[u8; 64], Box<dyn Error>> {
    let mut value = [0; 64];
    input.read_exact(&mut value)?;
    Ok(value)
}

fn main() -> Result<(), Box<dyn Error>> {
    let bytes = std::fs::read(
        std::env::args_os()
            .nth(1)
            .ok_or("missing batch operand file")?,
    )?;
    let mut input = bytes
        .strip_prefix(b"BATCH01\0")
        .ok_or("invalid batch operand header")?;
    let width = number(&mut input)?;
    let rows = number(&mut input)?;
    let stride = number(&mut input)?;
    let block = number(&mut input)?;
    let count = number(&mut input)?;
    let random = words(&mut input)?;
    let test = words(&mut input)?;
    let structured = groups(&mut input)?;
    let responses = groups(&mut input)?;
    let weight_words = width.checked_mul(rows).ok_or("weight size overflow")?;
    let response_words = width.checked_mul(stride).ok_or("response size overflow")?;
    let column_words = rows.checked_mul(block).ok_or("column size overflow")?;
    if block == 0
        || stride % block != 0
        || count > stride / block
        || random.len() != weight_words
        || test.len() != response_words
        || structured.len() != responses.len()
        || structured.iter().any(|row| row.len() != weight_words)
        || responses.iter().any(|row| row.len() != response_words)
    {
        return Err("inconsistent batch operand dimensions".into());
    }
    #[cfg(batch_column_authentication)]
    let transcript = std::fs::read(
        std::env::args_os()
            .nth(2)
            .ok_or("missing batch authentication replay")?,
    )?;
    #[cfg(batch_column_authentication)]
    let mut hashes = transcript.as_slice();
    #[cfg(batch_column_authentication)]
    let root = digest(&mut hashes)?;
    for _ in 0..count {
        let slot = number(&mut input)?;
        let index = number(&mut input)?;
        let column = words(&mut input)?;
        if slot >= count || index >= stride / block || column.len() != column_words {
            return Err("out-of-range batch callback operand".into());
        }
        #[cfg(batch_column_authentication)]
        let result = {
            let observed = digest(&mut hashes)?;
            let path_len = number(&mut hashes)?;
            let depth = (usize::BITS - (stride / block - 1).leading_zeros()) as usize;
            if path_len != depth + 1 {
                return Err("inconsistent batch authentication path length".into());
            }
            let path = (0..path_len)
                .map(|_| digest(&mut hashes))
                .collect::<Result<Vec<_>, _>>()?;
            let mut replies = (0..depth)
                .map(|_| {
                    Ok((
                        digest(&mut hashes)?,
                        digest(&mut hashes)?,
                        digest(&mut hashes)?,
                    ))
                })
                .collect::<Result<Vec<_>, Box<dyn Error>>>()?
                .into_iter();
            let mut mismatch = false;
            let result = extracted::batch_gold_vector_native_column(
                observed,
                root,
                &path,
                |(left, right)| match replies.next() {
                    Some((expected_left, expected_right, value))
                        if (left, right) == (expected_left, expected_right) =>
                    {
                        value
                    }
                    _ => {
                        mismatch = true;
                        [0; 64]
                    }
                },
                &random,
                &test,
                &column,
                &structured,
                &responses,
                width,
                rows,
                stride,
                index,
                block,
            );
            if mismatch || replies.next().is_some() {
                return Err(format!(
                    "extracted authentication issued different node queries at slot {slot}"
                )
                .into());
            }
            result
        };
        #[cfg(not(batch_column_authentication))]
        let result = extracted::batch_gold_vector_native_worker(
            true,
            &random,
            &test,
            &column,
            &structured,
            &responses,
            width,
            rows,
            stride,
            index,
            block,
        );
        if result.is_err() {
            return Err(
                format!("extracted worker rejected native slot {slot} at index {index}").into(),
            );
        }
        println!("{slot} {index}");
    }
    if !input.is_empty() {
        return Err("trailing batch operand words".into());
    }
    #[cfg(batch_column_authentication)]
    if !hashes.is_empty() {
        return Err("trailing batch authentication replay".into());
    }
    Ok(())
}

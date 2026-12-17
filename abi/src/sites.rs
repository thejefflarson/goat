//! The `goat.sites` custom section: the source range (byte offsets) of each
//! call site into the prelude, in site-number order, as pairs of little-endian
//! `u32`. A host reads it when `goat.trap` fires, to blame the user's call.

pub const SECTION: &str = "goat.sites";

/// The bytes of the section's contents for `sites`.
pub fn encode(sites: &[(usize, usize)]) -> impl Iterator<Item = u8> + '_ {
    sites
        .iter()
        .flat_map(|&(start, end)| [start as u32, end as u32])
        .flat_map(u32::to_le_bytes)
}

/// The ranges in a section's contents.
pub fn decode(table: &[u8]) -> impl Iterator<Item = (usize, usize)> + '_ {
    let word = |w: &[u8]| u32::from_le_bytes(w.try_into().unwrap()) as usize;
    table
        .as_chunks::<8>()
        .0
        .iter()
        .map(move |pair| (word(&pair[..4]), word(&pair[4..])))
}

/// The ranges in the `goat.sites` custom section of the module `wasm`.
#[cfg(feature = "alloc")]
pub fn in_module(wasm: &[u8]) -> alloc::vec::Vec<(usize, usize)> {
    fn leb(bytes: &mut &[u8]) -> Option<usize> {
        let (mut value, mut shift) = (0usize, 0);
        loop {
            let (&byte, rest) = bytes.split_first()?;
            *bytes = rest;
            value |= usize::from(byte & 0x7f).checked_shl(shift)?;
            if byte & 0x80 == 0 {
                return Some(value);
            }
            shift += 7;
        }
    }
    let mut rest = wasm.get(8..).unwrap_or_default();
    while let Some((&id, tail)) = rest.split_first() {
        rest = tail;
        let Some(size) = leb(&mut rest) else { break };
        let Some((mut section, tail)) = rest.split_at_checked(size) else {
            break;
        };
        rest = tail;
        if id != 0 {
            continue;
        }
        let Some(name_len) = leb(&mut section) else {
            continue;
        };
        let Some((name, table)) = section.split_at_checked(name_len) else {
            continue;
        };
        if name == SECTION.as_bytes() {
            return decode(table).collect();
        }
    }
    alloc::vec::Vec::new()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ranges_round_trip() {
        let sites = [(0, 3), (72, 88), (1 << 20, (1 << 20) + 5)];
        let mut bytes = [0u8; 24];
        for (slot, byte) in bytes.iter_mut().zip(encode(&sites)) {
            *slot = byte;
        }
        assert!(decode(&bytes).eq(sites));
    }
}

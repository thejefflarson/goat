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

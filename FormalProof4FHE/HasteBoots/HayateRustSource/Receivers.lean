module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Library

@[expose] public section
-- Generated from mutable places by scripts/check-hayate-source.py.
namespace FormalProof4FHE.HasteBoots.HayateRustSource
open HayateRustCalls

/-- Constructor destination or borrowed local, and the borrow temporary.
    The constructor has no temporary. -/
def hashPlace : Nat → Nat → Option (Nat × Nat)
  -- pcs::classical_profile::impl::id
  | 55, 1 => some (12, 0)
  | 55, 4 => some (12, 14)
  | 55, 6 => some (12, 19)
  -- pcs::matrix_weighted::whir::impl::context_digest
  | 71, 1 => some (13, 0)
  | 71, 2 => some (13, 15)
  | 71, 3 => some (13, 20)
  -- snarks::packed_extension_lookup::canonical::mult_gkr::impl::context
  | 81, 2 => some (11, 0)
  | 81, 3 => some (11, 13)
  | 81, 4 => some (11, 18)
  | 81, 5 => some (11, 23)
  | 81, 6 => some (11, 31)
  | 81, 7 => some (11, 39)
  -- snarks::packed_extension_lookup::canonical::mult_gkr::stacked_virtual_slot_commitments
  | 82, 1 => some (14, 0)
  | 82, 2 => some (14, 16)
  | 82, 3 => some (14, 21)
  | 82, 4 => some (14, 26)
  | 82, 5 => some (14, 37)
  -- pcs::whir::verify_pow
  | 129, 2 => some (19, 0)
  | 129, 3 => some (19, 21)
  | 129, 4 => some (19, 26)
  | 129, 5 => some (19, 31)
  | 129, 6 => some (19, 38)
  -- pcs::whir::hash_value
  | 142, 1 => some (3, 0)
  | 142, 2 => some (3, 13)
  | 142, 3 => some (3, 32)
  | 142, 4 => some (3, 27)
  -- pcs::whir::hash_value_fixed<liftDigest>
  | 150, 1 => some (3, 0)
  | 150, 2 => some (3, 15)
  | 150, 3 => some (3, 34)
  | 150, 4 => some (3, 29)
  -- pcs::utils::hash::Hash::hash_internal_node
  | 151, 1 => some (5, 0)
  | 151, 2 => some (5, 9)
  | 151, 3 => some (5, 28)
  | 151, 4 => some (5, 33)
  | 151, 5 => some (5, 37)
  -- pcs::whir::hash_value_fixed<helper97>
  | 152, 1 => some (3, 0)
  | 152, 2 => some (3, 15)
  | 152, 3 => some (3, 34)
  | 152, 4 => some (3, 29)
  -- pcs::whir::hash_plain_group_leaf
  | 159, 3 => some (55, 0)
  | 159, 4 => some (55, 57)
  | 159, 5 => some (55, 62)
  -- pcs::whir::hash_value_fixed<helper106>
  | 161, 1 => some (3, 0)
  | 161, 2 => some (3, 15)
  | 161, 3 => some (3, 34)
  | 161, 4 => some (3, 29)
  -- pcs::whir::hash_value_fixed<extensionFixed>
  | 162, 1 => some (3, 0)
  | 162, 2 => some (3, 15)
  | 162, 3 => some (3, 34)
  | 162, 4 => some (3, 29)
  -- pcs::whir::hash_value_fixed<helper112>
  | 167, 1 => some (3, 0)
  | 167, 2 => some (3, 15)
  | 167, 3 => some (3, 34)
  | 167, 4 => some (3, 29)
  -- pcs::whir::hash_value_fixed<helper116>
  | 171, 1 => some (3, 0)
  | 171, 2 => some (3, 15)
  | 171, 3 => some (3, 34)
  | 171, 4 => some (3, 29)
  -- pcs::whir::hash_value_fixed<helper117>
  | 172, 1 => some (3, 0)
  | 172, 2 => some (3, 15)
  | 172, 3 => some (3, 34)
  | 172, 4 => some (3, 29)
  | _, _ => none

/-- The SHAKE return is written directly to the return place. -/
def returnsReset : Nat → Nat → Bool
  | 55, 6 => true
  | 71, 3 => true
  | 142, 3 => true
  | 150, 3 => true
  | 151, 5 => true
  | 152, 3 => true
  | 159, 5 => true
  | 161, 3 => true
  | 162, 3 => true
  | 167, 3 => true
  | 171, 3 => true
  | 172, 3 => true
  | _, _ => false

/-- A nested method writes the unchanged digest to the return place. -/
def forwardsDigest : Nat → Nat → Bool
  | 123, 1 => true
  | 133, 1 => true
  | 138, 1 => true
  | 146, 1 => true
  | 147, 1 => true
  | 148, 1 => true
  | 159, 1 => true
  | 159, 2 => true
  | 160, 1 => true
  | 160, 2 => true
  | 166, 1 => true
  | 168, 1 => true
  | 169, 1 => true
  | 174, 1 => true
  | 174, 2 => true
  | 174, 3 => true
  | _, _ => false

end FormalProof4FHE.HasteBoots.HayateRustSource

module
public import FormalProof4FHE.HasteBoots.NativeCanonicalLookupWire
public import FormalProof4FHE.HasteBoots.NativeFieldRepresentation
@[expose] public section

/-! Exact structural schema of the existing native linear source/relations
frame. The raw source order, aliases, coefficients and indices are retained. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearMessage
open NativePrefixCodec (Vector Codec product vector usize)
open NativeCanonicalLookupWire (Source)
open NativeFieldRepresentation (GoldWord)

abbrev Data := Vector Source × Vector (Vector (GoldWord × NativeUsizeMessage.Usize))

def codec : Codec Data := product NativeCanonicalLookupWire.sourcesCodec (vector (vector (product usize usize)))

def label : InputIndexedOracle.Input := NativeTranscript.utf8 "packed canonical linear relations v1"

end FormalProof4FHE.HasteBoots.NativeGoldLinearMessage

module
public import FormalProof4FHE.HasteBoots.NativeBabyBearAccumulatorWire
public import FormalProof4FHE.HasteBoots.NativeLookupRequestWire
@[expose] public section

/-! Field-independent source metadata of the packed accumulator. Both fields
serialize the endpoints as vectors of native unsigned words. -/
namespace FormalProof4FHE.HasteBoots.NativeAccumulatorSourceWire
open NativePrefixCodec (Codec product usize Vector)
open NativeUsizeMessage (Usize)
open NativeLookupRequestWire (Row rowCodec)
open NativeCanonicalLookupWire (Source sourcesCodec)

abbrev Fields := (Usize × Usize × Usize) × Row × Row × Vector Source

def codec : Codec Fields :=
  product (product usize (product usize usize)) (product rowCodec (product rowCodec sourcesCodec))

def widen (row : NativeBabyBearWordCodec.Row) : Row :=
  ⟨row.val.map NativeFieldWire.babyU64, by simpa using row.property⟩

theorem row_encode (row : NativeBabyBearWordCodec.Row) :
    rowCodec.encode (widen row) = NativeBabyBearWordCodec.rowCodec.encode row := by
  change NativeUsizeMessage.encode ⟨(row.val.map NativeFieldWire.babyU64).length,_⟩ ++
    (row.val.map NativeFieldWire.babyU64).flatMap NativeUsizeMessage.encode =
    NativeUsizeMessage.encode ⟨row.val.length,_⟩ ++ row.val.flatMap NativeFieldWire.baby
  rw [List.flatMap_map]
  congr 1
  exact congrArg NativeUsizeMessage.encode (Fin.ext (List.length_map ..))

theorem baby_encode (fields : NativeBabyBearAccumulatorWire.Fields) :
    codec.encode (fields.1,widen fields.2.1,widen fields.2.2.1,fields.2.2.2) =
      NativeBabyBearAccumulatorWire.codec.encode fields := by
  change _ ++ (rowCodec.encode _ ++ (rowCodec.encode _ ++ _)) = _
  rw [row_encode,row_encode]
  rfl

end FormalProof4FHE.HasteBoots.NativeAccumulatorSourceWire

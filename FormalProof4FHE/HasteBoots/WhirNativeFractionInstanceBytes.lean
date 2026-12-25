module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceGroups

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceBytes
open WhirCacheAgreement (Commitments)
open WhirMultiProof (array Quartic)
open WhirInstanceFrame (code vector payload)
open WhirNativeFractionInstanceGroups (groups)
open WhirGateWire (Four scalar four)
open WhirGroupSlots (Row)
open NativeRootMessage (Digest)
noncomputable section

theorem digest (v : Row → Digest) :
    vector List.ofFn v = [4] ++ (List.ofFn (v 0) ++ (List.ofFn (v 1) ++
        (List.ofFn (v 2) ++ List.ofFn (v 3)))) := by
  unfold vector
  rw [WhirInstanceFrame.count_byte]
  change _ ++ array List.ofFn (n := 4) v = _
  simp only [array,List.ofFn_succ,List.ofFn_zero,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem data (c : Commitments) (p : Four) :
    payload c (groups c) p = List.ofFn c.ctx ++ (vector List.ofFn c.roots ++
      (vector List.ofFn c.roots ++ ([4,0,0,0,0] ++ ([4,1,1,1,1] ++ ([4] ++ four p))))) := by
  rfl

theorem size (c : Commitments) (p : Four) :
    (payload c (groups c) p).length = 721 := by
  rw [data]
  simp only [List.length_append,List.length_ofFn,WhirInstanceFrame.digest_len,
    WhirGateWire.four_size]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionInstanceBytes

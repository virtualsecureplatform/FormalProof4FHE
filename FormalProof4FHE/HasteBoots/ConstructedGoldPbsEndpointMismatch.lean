module
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorEndpointValues
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindSplit
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointMismatch
open NativeGoldAccumulatorEndpointValues
open NativeGoldAccumulatorArithmeticMiss (Flat)
open NativeFieldRepresentation (goldValue)
open NativeGoldKeySwitchMeaning (address)
open ConstructedGoldPbsBlindSplit (poly)
noncomputable section

/-- A mismatch of ciphertexts witnesses a nonzero packed vector within the
512 cells tested by the two-half endpoint check. -/
theorem mismatch (source : Flat) (row : ℕ) (endpoint : NativeLookupRequestWire.Row)
    (different : poly source row ≠ fun half i => goldValue (endpoint.val.getD (address 1024 half i) 0)) :
    ∃ j < 2^9, (rowSlice source row-publicSlice endpoint) j ≠ 0 := by
  by_contra! zero
  apply different
  funext half i
  have small : i.val < 1024 := i.isLt
  let h : ℕ := if half then 1 else 0
  have one : h ≤ 1 := by cases half <;> decide
  let j := 256*h+i.val/4
  have div : j/256 = h := by dsimp [j]; omega
  have rem : j%256 = i.val/4 := by dsimp [j]; omega
  have bound : j < 512 := by dsimp [j]; omega
  let k : Fin 4 := ⟨i.val%4, Nat.mod_lt _ (by decide)⟩
  have eq := congrFun (zero j bound) k
  change rowSlice source row j k - publicSlice endpoint j k = 0 at eq
  have equal := sub_eq_zero.mp eq
  have idx : i.val/4*4+k.val = i.val := by dsimp [k]; omega
  simp only [rowSlice,publicSlice,div,rem,halfTable,halfWords,idx,
    List.getElem?_take_of_lt small,List.getElem?_drop] at equal
  have blockIdx : ((row+1024*h)*1024+i.val)/4 = (1024*h+row)*256+i.val/4 := by omega
  have laneIdx : ((row+1024*h)*1024+i.val)%4 = i.val%4 := by omega
  have addr : address 1024 half i = h*1024+i.val := by cases half <;> simp [address,h]
  simpa only [poly,NativeGoldNttLinkEvents.block, dite_eq_left (by decide : 0 < 4),
    show 2^10 = 1024 by decide, ← show h = (if half then 1 else 0) from rfl,
    blockIdx,laneIdx,addr,List.getD_eq_getElem?_getD] using equal

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsEndpointMismatch

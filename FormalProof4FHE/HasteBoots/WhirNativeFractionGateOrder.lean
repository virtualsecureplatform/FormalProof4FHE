module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionGateLocations

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionGateOrder
open WhirGateLayout (Expr Gate)
open WhirOtp (block scaled)
open WhirMultiProof (extValue)
open WhirGoldFour (K basis)
open WhirAuxBuilder (gate installed_gate)
open WhirLookupRegistration (Setup)
open WhirLookupLayout (slots)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeAllocation (equations gates Limits chain)
open WhirGkrTerminal (Data)
open WhirTopFraction (Row start masks)
open WhirNativeFractionEmptyGates (compiledGates vacant)
open WhirNativeFractionGateShape (Addresses top inner pair entry addresses zeroWord)
open WhirGkrCircuit (full allRows design)
open WhirTopCircuit (base)
open WhirHonestNativeJob (plan)
noncomputable section

open WhirNativeFractionGateInputs (topGate innerGate)
open WhirNativeFractionGateLocations
open WhirGkrLayout (Index ordinal product gateAt gateRange)
variable (x : Data L) (y : Data R)
local notation "p" => plan x y
local notation "f" => compiledGates p

theorem leftInner (j : Index L) (i : Row L) (u : Fin 3) :
    f (product (p).left j i u).idx = pair (inner 5002 (ordinal j i) u.val) := by
  rw [show 5002 = masks L + 20*slots L.keys by rw [leftPad,leftWidth]]
  exact (installed_gate (full p) (base (design p)) (allRows p)
    (.inr (.inl (j,i,u)))).trans (innerGate x _ _ (WhirHonestNativeAllocation.left _) _ _ _)

theorem rightInner (j : Index R) (i : Row R) (u : Fin 3) :
    f (product (p).right j i u).idx = pair (inner 23087 (ordinal j i) u.val) := by
  rw [show 23087 = masks R + 20*slots R.keys by rw [rightPad,rightWidth]]
  exact (installed_gate (full p) (base (design p)) (allRows p)
    (.inr (.inr (j,i,u)))).trans (innerGate y _ _ (WhirHonestNativeAllocation.right _) _ _ _)

theorem lastGates (k : Fin 1745) (ge : 1625 ≤ k.val) :
    f k = WhirHonestNativeJob.blank.gates k := by
  apply vacant
  rintro ⟨(⟨i,j⟩|⟨i,j⟩)|(u|u),eq⟩
  all_goals have h := congrArg Fin.val eq
  · change 0 + 5*i.val + j.val = k.val at h
    have a : i.val < 18 := i.isLt.trans_le leftWidth.le
    omega
  · change 1170 + 5*i.val + j.val = k.val at h
    have a : i.val < 13 := i.isLt.trans_le rightWidth.le
    omega
  · have a := (gateRange (p).left u).2
    change (gateAt (p).left u).val < 0 + 5*slots L.keys + 3*(20*slots L.keys) at a
    change (gateAt (p).left u).val = k.val at h
    rw [leftWidth,h] at a
    omega
  · have a := (gateRange (p).right u).2
    change (gateAt (p).right u).val < 1170 + 5*slots R.keys + 3*(10*slots R.keys) at a
    change (gateAt (p).right u).val = k.val at h
    rw [rightWidth,h] at a
    omega

theorem position (s : Setup) (i : ℕ) (pos : 0 < slots s.keys) (lt : i < s.layers*slots s.keys) :
    ∃ j : Index s, ∃ r : Row s, ordinal j r = i := by
  refine ⟨⟨i/slots s.keys,(Nat.div_lt_iff_lt_mul pos).mpr lt⟩,
    ⟨i%slots s.keys,Nat.mod_lt _ pos⟩,?_⟩
  exact Nat.div_add_mod' i _

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionGateOrder

import FormalProof4FHE.LWE.GSWOneCircularCompactParityProducts

/-! # Which responses are preserved on each translated parity code -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CompactLevels
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds

open NativeXor (Fits val)
open Tangent.Clique.Direct.Reorder.Block.Fixed

open CompactParity (Slots Covered belongs)
open LocalLevels (Internal Active Agrees Reads)
open NativeHints (address address_pair address_body address_public)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open IntervalBits (high low band)
open NativeParity (offset)

/-! ## An affine replacement on an arbitrary block of the fresh key -/

section
variable (k : ℕ)
local notation "W" => width k
local notation "R" => ZMod (modulus k)
local notation "Col" => Fin (count k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Z" => (2 : ZMod (modulus k))
local notation "outer" => NativeInterior.outside k
local notation "atPair" i:arg j:arg t:arg => levelRow k (i,Fin.succ j) t
variable {d a : ℕ} (ι : Slots d (a+2) ↪ Fin (dimension k)) (T : Finset (Fin (dimension k)))

def Inside := ∀ p, ι p ∈ T

noncomputable def E (l s : Ks) :=
  (CompactParity.sparse («R» := R) ι l).choose s

noncomputable def delta (l s : Ks) (c : Col) : R :=
  match address k c with
  | none => 0
  | some (i,j,t) =>
    if Active k T i j t then -(Z^t.val) * (2*(2^a*E k ι l s i j)) else 0

noncomputable def smooth (l s : Ks) := high k T (band k) s - delta k ι T l s

noncomputable def proxy (l s : Ks) :=
  offset s (outer (fun _ ↦ T) l) + smooth k ι T l s

theorem inside (l s : Ks) {i j : Pos} {t : Level} (h : Active k T i j t) :
    delta k ι T l s (atPair i j t) = -(Z^t.val) * (2*(2^a*E k ι l s i j)) := by
  simp [CompactLevels.delta,address_pair,h]

theorem outside (l s : Ks) {c : Col} (hc : ¬Internal k T c) :
    delta k ι T l s c = 0 := by
  revert hc
  refine NativePad.columns k (P := fun c ↦ ¬Internal k T c → delta k ι T l s c = 0)
    ?_ ?_ c
  · intro i _
    simp [CompactLevels.delta,address_public]
  intro i j t he
  cases j using Fin.cases with
  | zero => simp [CompactLevels.delta,address_body]
  | succ j =>
    simp only [CompactLevels.delta,address_pair]
    exact ite_eq_right (fun h ↦ he ⟨i,j,t,h,rfl⟩)

theorem formula (l s : Ks) {i j : Pos} {t : Level} (h : Active k T i j t) :
    smooth k ι T l s (atPair i j t) =
      -(Z^t.val) * (val (s i)*val (s j) - 2*(2^a*E k ι l s i j)) := by
  erw [smooth,Pi.sub_apply,inside k ι T l s h]
  obtain ⟨hi,hj,hn,ht⟩ := h
  cases hx : s i <;> cases hy : s j <;>
    simp [IntervalBits.high,IntervalBits.Live,address_pair,hi,hj,hn,ht,hx,hy,NativeXor.val]; ring

theorem fits (hk : band k < W) (l : Ks) (c : Col) :
    Fits (belongs ι l) (fun s ↦ smooth k ι T l s c) := by
  by_cases h : Internal k T c
  · obtain ⟨i,j,t,h,rfl⟩ := h
    have he := (CompactParity.sparse («R» := R) ι l).choose_spec.2.2 i j
    refine (he.mul (-(Z^(t.val-1)))).congr ?_
    intro s _
    rw [CompactLevels.formula k ι T l s h]
    change _ = _ * (_ - 2*(2^a*(CompactParity.sparse («R» := R) ι l).choose s i j))
    have ht := h.2.2.2
    rw [show Z^t.val = Z^(t.val-1)*2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  refine (NativeXor.constant (0:R)).congr ?_
  intro s _
  rw [smooth,Pi.sub_apply,outside _ _ _ _ _ h,LocalLevels.absent k T s c h,sub_zero]

end

section
variable (k : ℕ)
local notation "W" => width k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "outer" => NativeInterior.outside k
variable {d a : ℕ} (ι : Slots d (a+2) ↪ Fin (dimension k)) (T : Finset (Fin (dimension k)))

theorem fixed (hT : Inside k ι T) (l s : Ks) (hs : belongs ι l s) :
    NativeHints.record k T s = NativeHints.record k T l := by
  funext j
  exact CompactParity.untouched ι l s hs j.val fun ⟨p,hp⟩ ↦
    Finset.mem_compl.mp j.property (hp ▸ hT p)

theorem affine (hk : band k < W) (l : Ks) :
    ∃ (A : Mask) (v : Y), ∀ s, belongs ι l s →
      proxy k ι T l s = binaryEmbed s ᵥ* A + v := by
  choose u v hv using fits k ι T hk l
  let B : Mask := Matrix.of (fun i c ↦ u c i)
  let P := outer (fun _ ↦ T) l
  refine ⟨-P.1 + B,P.2 + v,?_⟩
  intro s hs
  have hp : smooth k ι T l s = binaryEmbed s ᵥ* B + v := by
    ext c
    exact hv c s hs
  rw [proxy,offset,hp,vecMul_add,vecMul_neg]
  unfold P
  abel

theorem phases (hT : Inside k ι T) (l s : Ks) (hs : belongs ι l s) :
    sig s = proxy k ι T l s + delta k ι T l s + low k T (band k) s := by
  have ho : outer (fun _ ↦ T) s = outer (fun _ ↦ T) l := by
    unfold NativeInterior.outside
    rw [fixed k ι T hT l s hs]
  rw [← NativePatch.stamp_offset,IntervalBits.phases k T (band k),proxy,smooth,ho]
  abel

end

/-! ## Preserving all the entries with short combined supports -/

section
variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Pos" => Fin (dimension k)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Z" => (2 : ZMod (modulus k))
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "atPair" i:arg j:arg t:arg => levelRow k (i,Fin.succ j) t
variable {d a : ℕ} (ι : Slots d (a+2) ↪ Fin (dimension k)) (T : Finset (Fin (dimension k)))

def Agreed (b c : Y) :=
  Agrees k T a b c ∧
    ∀ i j t, Active k T i j t → Covered ι i j → b (atPair i j t) = c (atPair i j t)

def Restricted (f : O) :=
  ∀ (A : Mask) (b c : Y), Agreed k ι T b c → f (save (A,b)) = f (save (A,c))

theorem covers {f : O} (hf : Reads k T a f) : Restricted k ι T f :=
  fun A b c h ↦ hf A b c h.1

theorem swapped (l s : Ks) {i j : Pos} {t : Level} (h : Active k T i j t) :
    delta k ι T l s (atPair i j t) = delta k ι T l s (atPair j i t) := by
  have h' : Active k T j i t := ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2⟩
  rw [inside k ι T l s h,inside k ι T l s h',E,(CompactParity.sparse
    («R» := R) ι l).choose_spec.1 s i j]

theorem relative (l s : Ks) {i j : Pos} {t u : Level}
    (h : Active k T i j t) (hu : Active k T i j u) (ht : u.val ≤ t.val) :
    delta k ι T l s (atPair i j t) =
      Z^(t.val-u.val) * delta k ι T l s (atPair i j u) := by
  rw [inside k ι T l s h,inside k ι T l s hu,← mul_assoc (Z^(t.val-u.val)),
    mul_neg,← pow_add,Nat.sub_add_cancel ht]

theorem preserved (l s : Ks) {i j : Pos} {t : Level} (h : Active k T i j t) (hc : Covered ι i j) :
    delta k ι T l s (atPair i j t) = 0 := by
  rw [inside k ι T l s h,E,(CompactParity.sparse («R» := R) ι l).choose_spec.2.1 s i j hc,
    mul_zero,mul_zero,mul_zero]

theorem agrees (l s : Ks) (b : Y) : Agreed k ι T (b + delta k ι T l s) b := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c hc
    rw [Pi.add_apply,outside _ _ _ _ _ hc,add_zero]
  · intro i j t h
    refine ⟨?_,?_,?_⟩
    · erw [Pi.add_apply,inside k ι T l s h]
      exact ParityGrid.low k t _ _
    · erw [Pi.add_apply,Pi.add_apply,swapped k ι T l s h]
      abel
    intro u hu ht
    erw [Pi.add_apply,Pi.add_apply,relative k ι T l s h hu ht,mul_add]
    abel
  intro i j t h hc
  erw [Pi.add_apply,preserved k ι T l s h hc,add_zero]

theorem invariant (f : O) (hf : Restricted k ι T f) (l s : Ks) (v : Y) :
    adj f s (v + delta k ι T l s) = adj f s v := by
  rw [IntervalGrid.formula,IntervalGrid.formula]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [IntervalGrid.trial,IntervalGrid.trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext y
  rw [← add_assoc,add_right_comm _ (delta k ι T l s)]
  rw [hf A _ _ (agrees k ι T l s _)]

end

end FormalProof4FHE.LWE.GSWOneCircular.CompactLevels

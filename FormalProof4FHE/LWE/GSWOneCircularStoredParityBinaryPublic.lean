import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryAuxiliary

/-! # The public matrix distribution alone is hard under native binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryPublic
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)



open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "S" => Circuit.wires k


open BinaryMatrix (Col Row table coord)
open Sum (inl inr)
local notation "Mat" => Matrix (Row k) (Col k) R
local notation "read" => unpack (native k) (publicSamples k)
local notation "W" => width k
local notation "D" => BinarySystem.width k

def inputs : Signals Mat := Set.range fun a : Row k × Col k × Fin W ↦
  fun A ↦ (word W (A a.1 a.2.1)).getLsbD a.2.2.val

theorem same (x : Batch k) (s : Secret k) :
    table k (save (x + (0,cross k s))) = table k (save (x + (0,0))) := by
  have he (j : Fin L) : cross k s (atRow j) = 0 :=
    inactive k s _ (public_untouched k _)
  simp only [BinaryMatrix.table,unpack,readView_storeTranscript,Prod.fst_add,Prod.snd_add,add_zero,
    Pi.add_apply,Pi.zero_apply,he]

theorem top (z : R) (i : Fin W) :
    (word W (BinarySystem.shift k (TopBit.tag k z))).getLsbD i.val =
      if i.val = D then (word W z).getLsbD i.val else false := by
  have hq := TopBit.even k
  have hv := z.val_lt
  have hu : i.val ≤ D := by
    have := i.isLt
    unfold BinarySystem.width
    unfold width at this
    omega
  have he : (↑H : R).val = H := ZMod.val_natCast_of_lt (by omega)
  simp only [BinarySystem.shift,TopBit.tag,decide_eq_true_eq,word,BitVec.getLsbD_ofNat,
    decide_eq_true i.isLt,Bool.true_and]
  by_cases hi : i.val = D
  · rw [hi,ite_eq_left rfl]
    split
    next hz =>
      rw [ZMod.val_zero,Nat.testBit_lt_two_pow (by positivity),
        Nat.testBit_lt_two_pow (by rw [BinarySystem.half]; exact hz)]
    next hz =>
      rw [he,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq,
        BinarySystem.half,Nat.div_self (by omega),Nat.div_eq_of_lt_le (k := 1)
          (by omega) (by omega)]
  rw [ite_eq_right hi]
  split
  · simp
  rw [he,← BinarySystem.half,Nat.testBit_two_pow]
  simp [Ne.symm hi]

theorem left (a : Fin N → R) (i : Fin N) :
    (∑ l, a l • coord k (inl l)) (inl i) = a i := by
  simp [Finset.sum_apply,coord,Pi.single_apply]

theorem right (a : Fin N → R) (c) :
    (∑ l, a l • coord k (inl l)) (inr c) = 0 := by
  simp [Finset.sum_apply,coord]

theorem entry (r : Row k) (c : Col k) (u : Fin W) :
    Builds S {fun v ↦ (word W (table k v r c)).getLsbD u.val} 0 := by
  rcases r with ⟨⟩ | (i | (i | (⟨⟩ | j)))
  · cases c with
    | inl l =>
      simp only [BinaryMatrix.table,of_apply,Sum.elim_inl,left,Carry.wire]
      by_cases h : Carry.bits k ≤ u.val
      · simp only [h,ite_true]
        exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
          ⟨_,⟨(some l,j₀,u),rfl⟩,rfl⟩
      simp only [h,ite_false]
      exact .constant _ _
    | inr d =>
      simp only [BinaryMatrix.table,of_apply,Sum.elim_inl,right]
      exact .constant _ _
  · simp only [BinaryMatrix.table,of_apply,Sum.elim_inl,Sum.elim_inr]
    exact .constant _ _
  · simp only [BinaryMatrix.table,of_apply,Sum.elim_inl,Sum.elim_inr]
    exact .constant _ _
  · simp only [BinaryMatrix.table,of_apply,Sum.elim_inl,Sum.elim_inr]
    exact .constant _ _
  simp only [BinaryMatrix.table,of_apply,Sum.elim_inr,Pi.sub_apply,Pi.add_apply]
  rcases c with l | (⟨⟩ | d)
  · simp only [left]
    simp [Finset.sum_apply,coord]
    exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
      ⟨_,⟨(some l,atRow j,u),rfl⟩,rfl⟩
  · simp [Finset.sum_apply,coord]
    change Builds S {fun v ↦ (word W (BinarySystem.shift k
      (TopBit.tag k ((read v).2 (atRow j))))).getLsbD u.val} 0
    simp only [top]
    by_cases h : u.val = D
    · simp only [ite_eq_left h]
      exact Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.single
        ⟨_,⟨(none,atRow j,u),rfl⟩,rfl⟩
    simp only [ite_eq_right h]
    exact .constant _ _
  simp [Finset.sum_apply,coord]
  exact .constant _ _

theorem wiring : Builds S (pull (table k) (inputs k)) 0 := by
  unfold inputs pull
  rw [← Set.range_comp]
  simpa only [mul_zero] using! bank _ (fun a : Row k × Col k × Fin W ↦ entry k a.1 a.2.1 a.2.2)

abbrev Algorithm := Mat → Col k → Bool

noncomputable def success (g : Algorithm k) := BinarySearch.success k (g ∘ table k)

theorem secure (hl : Hard dimension) (P : Polynomial ℕ) (G : ∀ j, Algorithm j)
    (hg : ∀ j c, Builds (inputs j) {fun A ↦ G j A c} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (success j (G j))) := by
  refine BinaryAuxiliary.full (P := P) (fun j ↦ {0}) 1 hl
    (by simp) (fun j ↦ G j ∘ BinaryMatrix.table j) ?_ ?_
  · intro j c
    have h := (hg j c).subst (BinaryMatrix.table j)
    rw [show pull (BinaryMatrix.table j) {fun A ↦ G j A c} = {(fun A ↦ G j A c) ∘ BinaryMatrix.table j}
      from Set.image_singleton] at h
    simpa only [zero_add] using! Builds.series (wiring j) h
  intro j x s
  refine ⟨0,Finset.mem_singleton_self _,by simp [applyShift],?_⟩
  funext i
  simp only [BinarySearch.project,Function.comp_apply,same,applyShift,Prod.fst_zero,
    Prod.snd_zero,vecMul_zero,add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryPublic

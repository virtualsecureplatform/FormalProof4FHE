import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryAdaptive

/-! # Removing all locally certified recoveries from the original circular security goal -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryResidual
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



open GSWQuadraticPreimageGSW
local notation "C" => columns (native k) N
local notation "V" => Fin N → R


open BinaryControls (visible patch)
open BinaryTemplates (Agree family)
local notation "X" => Layout.cross (native k) N (publicSamples k)


def Forced (d : ℕ) (f : Guess k) (x : Sample k) : Prop :=
  ∃ T : Finset (Fin N), 2^T.card ≤ d ∧
    ∀ y : Batch k, (x.2 + actual k x).1 = y.1 →
      (∀ j, visible k T j → (x.2 + actual k x).2 j = y.2 j) → f (save y) = x.1

noncomputable def residual (d : ℕ) (f : Guess k) :=
  expectation (source k) (fun x ↦ if Forced k d f x then 0 else reward k f x (actual k x))

def template (a : Secret k) : Batch k := genuine k + patch k a

theorem agreement (x : Sample k) (T : Finset (Fin N)) (a : Secret k) (ha : Agree x.1 T a)
    (j : Fin M) (hj : visible k T j) :
    (x.2 + actual k x).2 j = (x.2 + applyShift k (template k a) x.1).2 j := by
  have h := congrFun (BinaryControls.difference k x.1 a) j
  rw [Pi.add_apply,BinaryAdaptive.cancel k T _ _ ha j hj,add_zero] at h
  have he : applyShift k (template k a) x.1 =
      applyShift k (genuine k) x.1 + (0,(applyShift k (patch k a) x.1).2) := by
    simp [template,applyShift,genuine,vecMul_add,add_assoc]
  simp only [split_signal,he,Prod.snd_add,Pi.add_apply,h]

theorem local_list (d : ℕ) :
    ∃ Z : Finset (Batch k), Z.card ≤ d*(N+N+1) ∧
      ∀ (f : Guess k) (x : Sample k), Forced k d f x → ∃ z ∈ Z, response k f x z = 1 := by
  obtain ⟨a,ha⟩ := family N d
  refine ⟨Finset.univ.image (fun l ↦ template k (a l)),
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl),?_⟩
  rintro f x ⟨T,ht,he⟩
  obtain ⟨l,hl⟩ := ha x.1 T ht
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ l),?_⟩
  unfold response reward
  exact ite_eq_left (he (x.2 + applyShift k (template k (a l)) x.1) rfl (agreement k x T (a l) hl))

theorem compare (d : ℕ) (F : ∀ j, Guess j) (Z : Finset (Batch k))
    (hu : ∀ (f : Guess k) (x : Sample k), Forced k d f x → ∃ z ∈ Z, response k f x z = 1) :
    exclusive F k Z ≤ residual k d (F k) ∧ residual k d (F k) ≤ wins k (F k) := by
  rw [Correction.diagonal]
  constructor
  · apply Span.mono_E
    intro x
    by_cases h : Forced k d (F k) x
    · obtain ⟨z,hz,he⟩ := hu _ _ h
      have hp : 1 ≤ total F k Z x :=
        he.ge.trans (Finset.single_le_sum (fun z _ ↦ Affine.nonneg F k x z) hz)
      rw [ite_eq_right (show total F k Z x ≠ 0 by linarith),ite_eq_left h]
    rw [ite_eq_right h]
    unfold reward
    split_ifs <;> norm_num
  apply Span.mono_E
  intro x
  unfold reward
  split_ifs <;> norm_num

theorem circular_iff (hl : Hard dimension) (Q : Polynomial ℕ) :
    Circular ↔ ∀ (P : Polynomial ℕ) (F : ∀ j, Guess j),
      (∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) →
      negligible (fun j ↦ ENNReal.ofReal (residual j (Q.eval j) (F j))) := by
  choose Z hz hu using fun j ↦ local_list j (Q.eval j)
  rw [circular_iff_oneWay hl]
  constructor
  · intro h P F hf
    exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ F _ (hu j)).2)
      (h P F hf)
  intro h P F hf
  have ht : ∀ᶠ j in Filter.atTop, (Z j).card ≤ (Q*(size+size+1)).eval j :=
    Filter.Eventually.of_forall fun j ↦ by
      simpa only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq] using hz j
  exact (Affine.equivalence F hl hf Z _ ht).mpr
    (negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (compare j _ F _ (hu j)).1) (h P F hf))

theorem certified_negligible (hl : Hard dimension) (Q P : Polynomial ℕ) (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal
      (wins j (F j) - residual j (Q.eval j) (F j))) := by
  choose Z hz hu using fun j ↦ local_list j (Q.eval j)
  have ht : ∀ᶠ j in Filter.atTop, (Z j).card ≤ (Q*(size+size+1)).eval j :=
    Filter.Eventually.of_forall fun j ↦ by
      simpa only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq] using hz j
  refine negligible_of_le ?_ (Affine.menu F hl hf Z _ ht)
  intro j
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add'.mpr ((Affine.sandwich F j (Z j)).2.trans
    (add_le_add (compare j _ F _ (hu j)).1 le_rfl))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryResidual

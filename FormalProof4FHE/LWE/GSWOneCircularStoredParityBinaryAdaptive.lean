import FormalProof4FHE.LWE.GSWOneCircularStoredParityBinaryTemplates

/-! # Adaptive control access and per-input certificates for binary kernel search -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryAdaptive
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

theorem zero (u : V) (j : Fin M) (h : active k j = false) : X u j = 0 := by
  have hz := inactive k (fun _ ↦ true) j h
  clear h
  unfold count at j
  revert hz
  refine Fin.addCases (fun i ↦ ?_) (fun l ↦ ?_) j
  · simp [Layout.cross]
  simp only [cross,Layout.cross,Fin.addCases_right]
  cases he : (fullLayout (native k) N).coordinate l with
  | none => simp [quadratic_eq_zero_of_body _ _ he]
  | some i =>
    by_cases hi : i = encryptedIndex (native k) l
    · subst i; simp [quadratic_eq_zero_of_diagonal _ _ he]
    simp [dotProduct,mulVec,quadratic,he,hi,binaryEmbed,mul_ite]
    intro h
    simp [h]

theorem cancel (T : Finset (Fin N)) (s a : Secret k) (ha : Agree s T a)
    (j : Fin M) (hj : visible k T j) :
    X (binaryEmbed s - binaryEmbed a) j = 0 := by
  rcases hj with h | ⟨l,rfl,h⟩
  · exact zero k _ _ h
  have hz (i : Fin N) (hi : i ∈ T) :
      (binaryEmbed s - binaryEmbed a : V) i = 0 := by
    simp [binaryEmbed,ha i hi]
  rw [Layout.cross,Fin.addCases_right,dotProduct]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [mulVec,dotProduct,Finset.mul_sum]
  refine Finset.sum_eq_zero fun u _ ↦ ?_
  unfold quadratic
  split
  · simp
  next i hi =>
    split
    · simp
    split
    next hr =>
      split
      next hu =>
        rcases h with he | ⟨b,hb,hh⟩
        · rw [hr,hz _ he,zero_mul]
        rw [hi] at hh
        rw [hu,Option.some.inj hh,hz _ hb,mul_zero,mul_zero]
      simp
    simp

def Certificate (d : ℕ) (f : Guess k) : Prop :=
  ∀ x : Batch k, ∃ T : Finset (Fin N), 2^T.card ≤ d ∧
    ∀ y : Batch k, x.1 = y.1 → (∀ j, visible k T j → x.2 j = y.2 j) →
      f (save x) = f (save y)

theorem list (d : ℕ) :
    ∃ Z : Finset (Batch k), Z.card ≤ d*(N+N+1) ∧
      ∀ f : Guess k, Certificate k d f → BinaryAuxiliary.Covers k Z f := by
  obtain ⟨a,ha⟩ := family N d
  refine ⟨Finset.univ.image (fun l ↦ patch k (a l)),
    Finset.card_image_le.trans (by rw [Finset.card_univ,Fintype.card_fin]; exact le_rfl),?_⟩
  intro f hf x s
  obtain ⟨T,ht,he⟩ := hf (x + (0,cross k s))
  obtain ⟨l,hl⟩ := ha s T ht
  have hh (j) (hj : visible k T j) :
      (applyShift k (patch k (a l)) s).2 j = cross k s j := by
    have h := congrFun (BinaryControls.difference k s (a l)) j
    rwa [Pi.add_apply,cancel k T s _ hl j hj,add_zero] at h
  refine ⟨_,Finset.mem_image_of_mem _ (Finset.mem_univ l),
    (hh j₀ (.inl (public_untouched k _))).trans (BinaryAuxiliary.atFirst k s),he _ rfl ?_⟩
  intro j hj
  simp only [Prod.snd_add,Pi.add_apply,hh j hj]

variable (hl : Hard dimension) (P Q : Polynomial ℕ)
include hl

theorem secure (G : ∀ j, BinarySearch.Solver j)
    (hg : ∀ j i, Builds (Circuit.wires j) {fun v ↦ G j v i} (P.eval j))
    (hc : ∀ j, Certificate j (Q.eval j) (BinarySearch.project j (G j))) :
    negligible (fun j ↦ ENNReal.ofReal (BinarySearch.success j (G j))) := by
  choose Z hz hu using fun j ↦ list j (Q.eval j)
  refine BinaryAuxiliary.full (P := P) Z (Q*(size+size+1)) hl ?_ G hg
    (fun j ↦ hu j _ (hc j))
  exact Filter.Eventually.of_forall fun j ↦ by
    simpa only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq] using hz j

theorem recovery (F : ∀ j, Guess j)
    (hf : ∀ j i, Builds (Circuit.wires j) {fun v ↦ F j v i} (P.eval j))
    (hc : ∀ j, Certificate j (Q.eval j) (F j)) :
    negligible (fun j ↦ ENNReal.ofReal (wins j (F j))) := by
  choose Z hz hu using fun j ↦ list j (Q.eval j)
  refine BinaryAuxiliary.original F Z (Q*(size+size+1)) hl hf (fun j ↦ hu j _ (hc j)) ?_
  exact Filter.Eventually.of_forall fun j ↦ by
    simpa only [Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_mul,size_eq] using hz j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinaryAdaptive

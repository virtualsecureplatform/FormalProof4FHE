import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbe

/-! # Gate accounting for mask probes on ordinary binary LWE -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)

def unlabelled (hk : 3 ≤ k) (slot : Edge k → Fin M) (X : Batch k) : System k :=
  fun t ↦ sampleEq k hk X (slot t)

theorem trim_width (hk : 3 ≤ k) : ww ≤ W := by
  rw [Disclosure.Selective.Counts.high_width k (by omega)]
  unfold width scale
  nlinarith

theorem trim_bit (hk : 3 ≤ k) (x : R) (a : Fin ww) :
    (word ww (trim k hk x)).getLsbD a.val = (word W x).getLsbD a.val := by
  have ha := lt_of_lt_of_le a.isLt (trim_width k hk)
  have he : trim k hk x = (↑x.val : T) :=
    (congrArg (trim k hk) (ZMod.natCast_zmod_val x)).symm.trans (map_natCast _ _)
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true a.isLt,decide_eq_true ha,Bool.true_and]
  rw [he,ZMod.val_natCast,show D*D = 2^ww by rw [pow_add]; rfl,Nat.testBit_mod_two_pow,
    decide_eq_true a.isLt,Bool.true_and]

theorem unlabelled_gates (hk : 3 ≤ k) (slot : Edge k → Fin M) :
    built k (unlabelled k hk slot) 0 := by
  apply Builds.wires
  rintro _ ⟨_,h,rfl⟩
  rcases h with h|h
  · obtain ⟨j,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨i,a,rfl⟩ := Set.mem_iUnion.mp h
    exact ⟨(some i,slot j,⟨a.val,lt_of_lt_of_le a.isLt (trim_width k hk)⟩),
      funext fun X ↦ (trim_bit k hk (X.1 i (slot j)) a).symm⟩
  obtain ⟨j,a,rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨(none,slot j,⟨a.val,lt_of_lt_of_le a.isLt (trim_width k hk)⟩),
    funext fun X ↦ (trim_bit k hk (X.2 (slot j)) a).symm⟩

theorem probe_gates (j : Edge k) (i : Fin N) :
    Builds (systemWires k) (pull (probe k j i) (systemWires k)) (adder ww) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have ha := plus hq (system_mask k j i) (constant (-embedDigit k 1))
  have hu := (Builds.wires (Set.Subset.rfl : systemWires k ⊆ systemWires k)).parallel ha
  simp only [zero_add] at hu
  refine (hu.series (n := 0) (.wires ?_)).budget (by omega)
  rintro _ ⟨_,h,rfl⟩
  rcases h with h|h
  · obtain ⟨t,h⟩ := Set.mem_iUnion.mp h
    obtain ⟨l,a,rfl⟩ := Set.mem_iUnion.mp h
    by_cases he : t = j ∧ i = l
    · obtain ⟨rfl,rfl⟩ := he
      exact Or.inr ⟨a,by simp [Function.comp_def,probe,probeMask]⟩
    left
    exact Or.inl (Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr
      ⟨l,a,by simp [Function.comp_def,probe,probeMask,he]⟩⟩)
  obtain ⟨t,a,rfl⟩ := Set.mem_iUnion.mp h
  exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t,a,rfl⟩))

noncomputable def probeCost (J : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  l*(4*l+2)+J+1

theorem read_gates (hk : 3 ≤ k) (slot : Edge k → Fin M) (j : Edge k)
    (F : System k → Bool) (J : Polynomial ℕ) (hf : Builds (systemWires k) {F} (J.eval k)) :
    efficient k (readBits k F j ∘ unlabelled k hk slot) ((probeCost J).eval k) := by
  intro i
  have h := (probe_gates k j i).series (hf.subst (probe k j i))
  simp only [pull,Set.image_singleton] at h
  have ht := combine h (Builds.constant _ false) (fun x _ ↦ !x)
  have hu := Builds.series (unlabelled_gates k hk slot) (ht.subst (unlabelled k hk slot))
  simp only [zero_add,add_zero,pull,Set.image_singleton,adder,
    Disclosure.Selective.Counts.high_width k (by omega)] at hu
  simp only [probeCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one]
  exact hu

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

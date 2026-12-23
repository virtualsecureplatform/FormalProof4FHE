import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenRate

/-! # Compiling the changes in high digits of a proposed completion -/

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

def changes (X Y₀ : System k) : HighMasks k × Labels k :=
  (fun j i ↦ upperDigit k ((Y₀ j).1 i - (X j).1 i),
   fun j ↦ upperDigit k ((Y₀ j).2 - (X j).2))

theorem changes_exact (X Y₀ : System k) (h : agreesLow k X Y₀) :
    Y₀ = completeHigh k X (changes k X Y₀).1 (changes k X Y₀).2 := by
  funext j
  exact Prod.ext (funext fun i ↦ (difference_high k _ _ ((h j).1 i)).symm)
    (difference_high k _ _ (h j).2).symm

theorem high_bit (hk : 1 ≤ k) (x : T) :
    Eigen.flag (parityHom k hk (upperDigit k x)) = (word ww x).getLsbD w := by
  have hw : 0 < w := by rw [Disclosure.Selective.Counts.high_width k hk]; unfold scale; omega
  have he : ∀ z : ZMod 2, Eigen.flag z = decide (z.val = 1) := by decide
  rw [he,upperDigit,map_natCast,ZMod.val_natCast,word,BitVec.getLsbD_ofNat,
    decide_eq_true (show w < ww by omega),Bool.true_and]
  have ht := Nat.testBit_zero (x.val / 2^w)
  rw [Nat.testBit_div_two_pow,zero_add] at ht
  exact ht.symm

theorem change_bit (hk : 1 ≤ k) (f g : Batch k → T)
    (hf : Has raw ww f 0) (hg : Has raw ww g m) :
    Eigen.Bit raw (fun x ↦ parityHom k hk (upperDigit k (g x - f x)))
      (m + (0+scaleCost ww) + adder ww) := by
  have hq : D*D = 2^ww := by rw [pow_add]; rfl
  have hw : 0 < w := by rw [Disclosure.Selective.Counts.high_width k hk]; unfold scale; omega
  simp only [Eigen.Bit,high_bit k hk,sub_eq_add_neg]
  have hu := plus hq hg (negate hq hf)
  exact (hu.series (n := 0) (.wires (Set.singleton_subset_iff.mpr
    ⟨⟨w,by omega⟩,rfl⟩))).budget (by omega)

def asProposal (hk : 3 ≤ k) (r : Slots k) (H : Builder k) : Proposal k :=
  fun x ↦ changes k (unlabelled k hk r x) (H x)

noncomputable def changeCost (P : Polynomial ℕ) :=
  let d : Polynomial ℕ := 2*(Polynomial.X+1)
  let l := d+d
  let a := l*(4*l+2)
  P + (0+l*(2*a)) + a

theorem changes_ready (hk : 3 ≤ k) (r : Slots k) (H : Builder k) (P : Polynomial ℕ)
    (h : built k H (P.eval k)) :
    parityReady k (by omega) (asProposal k hk r H) ((changeCost P).eval k) := by
  have h₁ : 1 ≤ k := by omega
  have ht : (changeCost P).eval k = P.eval k + (0+scaleCost ww) + adder ww := by
    simp only [changeCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_zero,
      Polynomial.eval_one,Polynomial.eval_ofNat,Polynomial.eval_X,scaleCost,adder,
      Disclosure.Selective.Counts.high_width k h₁,scale]
  rw [ht]
  have hs (f : System k → T) (hf : Has (systemWires k) ww f 0) (g : Builder k)
      (a : ℕ) (hg : built k g a) : Has raw ww (f ∘ g) a := by
    simpa only [add_zero,pull,Has,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
      ← Set.range_comp,Function.comp_def] using! Builds.series hg (hf.subst g)
  have hu := unlabelled_gates k hk r
  constructor
  · exact fun j i ↦ change_bit k h₁ _ _ (hs _ (system_mask k j i) _ _ hu)
      (hs _ (system_mask k j i) _ _ h)
  exact fun j ↦ change_bit k h₁ _ _ (hs _ (system_body k j) _ _ hu) (hs _ (system_body k j) _ _ h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingNativeRate

/-! # Gate budget for adaptive equation builders -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "ww" => (w+w)
local notation "bitsOf" => Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires

open Disclosure.Selective.Counts (reduce_bit)

theorem initial_gates : Builds raw (pull (initialBatch k) (batch D N r₀ w)) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,a⟩,rfl⟩,rfl⟩
  refine ⟨(i,prefixIndex k j,⟨a.val,lt_of_lt_of_le a.isLt (Nat.sub_le _ _)⟩),?_⟩
  funext X
  cases i <;> exact (reduce_bit k _ a).symm

def built (F : Builder k) (b : ℕ) := Builds raw (pull F (systemWires k)) b

theorem supply_size (hk : 1 ≤ k) (F : Builder k) (b : ℕ) (h : built k F b) :
    Builds raw (pull (supply k F) (shortWires k)) (b + systemCost.eval k) := by
  have ht := (bundle (top_size k)).subst F
  have hs := (initial_gates k).parallel (h.series ht)
  rw [zero_add,Disclosure.Selective.Counts.high_width k hk] at hs
  simp only [systemCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  simpa only [shortWires,pull,Set.image_union,Set.image_image,Function.comp_def,supply,
    Disclosure.Selective.Counts.high_width k hk] using! hs

theorem search_size (hk : 1 ≤ k) (F : Builder k) (g : ShortSolver k)
    (b c : ℕ) (h : built k F b) (hg : ∀ i, Builds (shortWires k) {fun x ↦ g x i} c)
    (i : Fin N) :
    Builds raw {fun X ↦ (g ∘ supply k F) X i} (b + systemCost.eval k + c) := by
  simpa only [pull,Set.image_singleton] using!
    (supply_size k hk F b h).series ((hg i).subst (supply k F))

noncomputable def demand (Q : Polynomial ℕ) := Q + size + 1 + (Polynomial.X+1)^4

theorem demand_eval (Q : Polynomial ℕ) :
    (demand Q).eval k = Q.eval k + N + 1 + narrowPrecision k := by
  simp only [demand,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_pow,
    Polynomial.eval_X,size_eq]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

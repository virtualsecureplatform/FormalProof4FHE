import FormalProof4FHE.LWE.GSWOneCircularRadixDriftEquation

/-! # Absorbing digit carries into a single additive error -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open Recycle (rows)
open TriangleCenter (yes)
open RecycleVariance (error)
open NativeBias (uniform_average)

open WordPacking (digit)
open LatticeCrypto (centeredRepr)

/-! ## Absorbing the whole carry tape into one additive error -/

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "mag" x:arg => Int.natAbs (centeredRepr x)
local notation "Words" => Fin L → ZMod p
local notation "Tall" => Fin L → ZMod q
local notation "Ks" => Bits d
local notation "As" => Matrix (Fin d) (Fin L) (ZMod p)
local notation "Tr" => BatchTranscript (ZMod p) d L
local notation "V" => Fin d → ZMod q
local notation "Single" => (Fin d → ZMod q) × ZMod q
local notation "Test" => ((Fin d → ZMod q) × ZMod q) → ProbComp Bool

def coins (q L r t : ℕ) [NeZero q] :=
  ProbComp.sampleIID L (UniformInterval.sample q r t)

def offset (q L r : ℕ) : Fin L → ZMod q := fun _ ↦ r

def sample (p L r t : ℕ) (F : Test) (X : Single) : ProbComp Bool := do
  let f ← coins q L r t
  F (X.1,X.2 + collect p (offset q L r + f))

def simulate (r t : ℕ) (F : Test) (X : Tr) : ProbComp Bool :=
  sample p L r t F (pair q X)

def equation (s : Ks) (z : Q) (a : V) : (V) × Q := (a,sum s a z)

theorem fixed (hq : q = p^L) (r t : ℕ) (s : Ks) (A : As) (z e : Words)
    {B : ℕ} (he : ∀ i, mag (e i) ≤ B) (F : Test) :
    |yes (sample p L r t F (equation s (assemble q z) (vector q A))) -
      yes (simulate r t F (A,binaryEmbed s ᵥ* A + (e + z)))| ≤ Reduction.loss L r t (d+B+1) := by
  obtain ⟨f,hf,hh⟩ := carry hq s A z e he
  let y := assemble q (binaryEmbed s ᵥ* A + (e + z))
  let K : Tall → ProbComp Bool := fun x ↦ F (vector q A,y + collect p x)
  have h := Affine.Lossy.flood r t (d+B+1) (offset q L r) f hf K
  have hg (x : Tall) : sum s (vector q A) (assemble q z) +
      collect p (offset q L r + x) = y + collect p (offset q L r + f + x) := by
    rw [hh,collect_add,collect_add,collect_add]
    dsimp [y]
    abel
  refine le_trans (le_of_eq ?_) ((abs_probOutput_toReal_sub_le_tvDist _ _).trans h)
  simp only [simulate,sample,pair,equation,coins,yes,hg,K,y]

end

/-! ## Simulation for every digit correction and every bounded noise law -/

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" x:arg => Int.natAbs (centeredRepr x)
local notation "Words" => Fin L → ZMod p
local notation "Ks" => Bits d
local notation "As" => Matrix (Fin d) (Fin L) (ZMod p)
local notation "Tr" => BatchTranscript (ZMod p) d L
local notation "V" => Fin d → ZMod q
local notation "Single" => (Fin d → ZMod q) × ZMod q
local notation "Test" => ((Fin d → ZMod q) × ZMod q) → ProbComp Bool

open NativeBias (iid_average)

def one (p L r t : ℕ) (Z : Ks → Q) : ProbComp ((V) × Q) := do
  let s ← $ᵗ Bits d
  let a ← $ᵗ (Fin d → ZMod q)
  let f ← coins q L r t
  pure (a,sum s a (Z s) + collect p (offset q L r + f))

omit [NeZero p] in
theorem evaluate (Z : Ks → Q) (r t : ℕ) (F : Test) :
    score (one p L r t Z) F = 𝔼 s : Ks, 𝔼 a : V,
      yes (sample p L r t F (equation s (Z s) a)) := by
  simp only [one,score,sample,equation,yes,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]

theorem many (χ : ProbComp P) (z : Ks → Words) (F : Tr → ProbComp Bool) :
    score (PackedTriangle.source χ z) F = 𝔼 s : Ks,
      expectation (ProbComp.sampleIID L χ) fun e ↦ 𝔼 A : As,
        yes (F (A,binaryEmbed s ᵥ* A + (e + z s))) := by
  simp only [PackedTriangle.source,score,yes,bind_assoc,LawfulMonad.pure_bind,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  refine Finset.expect_congr rfl fun s _ ↦ congrArg (expectation _) (funext fun e ↦ ?_)
  exact Fintype.expect_equiv rows _ _ fun A ↦ rfl

theorem compare (hq : q = p^L) (r t : ℕ) (χ : ProbComp P) (z : Ks → Words)
    {B : ℕ} (hχ : ∀ x ∈ support χ, mag x ≤ B) (F : Test) :
    |score (one p L r t (fun s ↦ assemble q (z s))) F -
      score (PackedTriangle.source χ z) (simulate r t F)| ≤ Reduction.loss L r t (d+B+1) := by
  rw [evaluate,many]
  refine uniform_average _ _ fun s ↦ ?_
  rw [← expectation_const (ProbComp.sampleIID L χ)
    (𝔼 a : V, yes (sample p L r t F (equation s (assemble q (z s)) a)))]
  refine iid_average _ _ _ fun e he ↦ ?_
  rw [← Fintype.expect_equiv (uniformMasks hq)
    (fun A ↦ yes (sample p L r t F (equation s (assemble q (z s)) (vector q A))))
    _ (fun _ ↦ rfl)]
  exact uniform_average _ _ fun A ↦ fixed hq r t s A (z s) e
    (fun j ↦ hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)) F

theorem ideal_fixed (hq : q = p^L) (F : Test) (u : Q) :
    (𝔼 X : Tr, yes (F (vector q X.1,assemble q X.2 + u))) =
      𝔼 Y : Single, yes (F Y) := by
  refine Fintype.expect_equiv ((joint hq).trans (Equiv.addRight (0,u))) _ _ fun X ↦ ?_
  change _ = yes (F (vector q X.1 + 0,assemble q X.2 + u))
  rw [add_zero]

theorem uniform (hq : q = p^L) (r t : ℕ) (F : Test) :
    score ($ᵗ Tr) (simulate r t F) = score ($ᵗ Single) F := by
  unfold score simulate sample
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  conv_rhs => rw [← expectation_const (coins q L r t) (Pr[= true | ($ᵗ Single) >>= F].toReal)]
  refine congrArg (expectation _) (funext fun f ↦ ?_)
  simp only [PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact ideal_fixed hq F _

end

end FormalProof4FHE.LWE.GSWOneCircular.RadixDrift

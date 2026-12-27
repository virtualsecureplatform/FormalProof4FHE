import FormalProof4FHE.LWE.GSWOneCircularSimultaneousKeysOpenings

/-! # A model supported on simultaneous openings under binary LWE -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SimultaneousKeys
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot)
open HelperEntropy (Projection Image Base Observation displacement charge)
open LeftoverHash (binarySubsetSum)
open PlantedMasks (pulse blend blend_energy)
open HelperEntropy (modulus_split expand perturb compressed padding)
open NativePublic (offset rowMask row_phase)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse (support_mono)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## Independent mask randomness and error tape -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Y" => Affine.Body k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "idx" => atRoot k
local notation "m" => count (atRoot k) + count (atRoot k)
local notation "Pmat" => HelperEntropy.Projection k

local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Toss" => Recycle.Coins (count (atRoot k) + count (atRoot k)) (count k)
local notation "Err" => Matrix (Fin N) (Fin (m)) (ZMod (modulus (atRoot k)))
local notation "ErrLaw" => matrixErrorSampler N (m) (narrow (atRoot k))
local notation "Seed" => (Low) × (Toss) × Base k × (Err)
local notation "aux" => NativeAux.compressedView k
local notation "Coin" => NativeAux.draw k

def seeds : ProbComp (Seed) := do
  let c ← $ᵗ Low
  let h ← $ᵗ Toss
  let H ← $ᵗ Base k
  let E ← ErrLaw
  return (c,h,H,E)

theorem bound_seeds (x : Seed) (hx : x ∈ support (seeds k)) :
    x.2.2.2 ∈ support ErrLaw := by
  simp only [seeds,support_bind,Set.mem_iUnion,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨_,_,_,_,_,_,E,hE,rfl⟩ := hx
  exact hE

def generate (hk : idx ≤ k) (C : Pmat) (x : Seed) (e : Y) (s : Ks) : Obs :=
  raw k hk C x.1 x.2.1 x.2.2.1 x.2.2.2 e s

theorem draw_eq (hk : idx ≤ k) :
    Coin hk = (do
      let C ← $ᵗ Pmat
      let x ← seeds k
      let e ← Noise
      return generate k hk C x e) := by
  simp only [seeds,bind_assoc,LawfulMonad.pure_bind]
  rfl

theorem expand_mean (hk : idx ≤ k) (s : Ks) (z : Obs) (F : O → ℝ) :
    expectation (aux hk s z) F =
      𝔼 C : Pmat, expectation (seeds k) fun x ↦ expectation Noise fun e ↦
        F (save (generate k hk C x e s + z)) := by
  simp only [NativeAux.compressedView,expectation_map,draw_eq,Span.bind_E,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    expectation_pure]

end

/-! ## Exponential multiplicity with high probability for each source key -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "idx" => atRoot k
local notation "Pmat" => HelperEntropy.Projection k

local notation "fee" => HelperEntropy.charge k
local notation "Safe" => SharedErrors.Robust (wideRadius k) (retries k) (displacement k)
local notation "aux" => NativeAux.compressedView k
local notation "sigma" => ProjectionFibers.depth k

def joint (hk : idx ≤ k) (s : Ks) (p : Fin N) := aux hk s (shift k s p)

noncomputable def residual (i : ℕ) := (1/2:ℝ)^i + (HelperEntropy.charge i + HelperEntropy.charge i)

theorem residual_small : negligible (fun i ↦ ENNReal.ofReal (residual i)) :=
  negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
    (negligible_ofReal_add HelperEntropy.charge_small HelperEntropy.charge_small)

theorem numerous (hk : idx ≤ k) (hr : ProjectionFibers.Room k) (h2 : 2 ≤ k)
    (s : Ks) (p : Fin N) :
    (expectation (joint k hk s p) fun X ↦ flag (¬ Many k s p X)) ≤ residual k := by
  let miss := fun C : Pmat ↦ flag ((ProjectionFibers.pool k s p C).card < 2^sigma)
  rw [joint,expand_mean]
  refine le_trans (b := 𝔼 C, (miss C + (fee + fee))) ?_ ?_
  · apply Finset.expect_le_expect
    intro C _
    rw [← expectation_const (seeds k) (miss C + _)]
    refine support_mono _ fun x hx ↦ ?_
    refine le_trans (b := expectation Noise fun e ↦ miss C + flag (¬ Safe e))
      (support_mono _ fun e _ ↦ ?_) ?_
    · have hh : 2^sigma ≤ (ProjectionFibers.pool k s p C).card → Safe e →
          Many k s p (save (generate k hk C x e s + shift k s p)) :=
        fun hC he ↦ common k hk C _ _ _ _ (bound_seeds k x hx) e he s p hC
      unfold miss flag
      split_ifs <;> norm_num
      exact ‹¬ Many _ _ _ _› (hh (le_of_not_gt (by assumption)) (by assumption))
    rw [expectation_add,expectation_const]
    exact add_le_add le_rfl (SharedErrors.all_shifts k h2)
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add (ProjectionFibers.abundant k hr s p) le_rfl

end

/-! ## A proof distribution supported entirely on simultaneous openings -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "O" => StoredParity.Circuit.View k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "Y" => Affine.Body k
local notation "Noise" => ProbComp.sampleIID (count k) (fresh k)
local notation "idx" => atRoot k
local notation "W" => wideRadius k

theorem default_many (s : Ks) (p : Fin N) : Many k s p (save (shift k s p)) := by
  have hz : (0 : Y) ∈ support Noise :=
    (SharedErrors.centered_bounds (r := W) (t := retries k)
      (by unfold retries scale; positivity) _).mpr
        (by intro i; simp [LatticeCrypto.centeredRepr_eq_valMinAbs])
  refine ⟨?_, ProjectionFibers.opposite s p, ?_, ?_⟩
  · have hh := valid_of k s (shift k s p).1 _ hz
    rwa [add_zero,← source,Prod.mk.eta] at hh
  · rw [ProjectionFibers.halves]
    exact Nat.pow_le_pow_right (by decide) (by unfold ProjectionFibers.depth; omega)
  intro t ht
  have hp : t p ≠ s p := (Finset.mem_filter.mp ht).2
  refine ⟨hp,?_⟩
  have hh := ordinary_of k t (shift k s p).1 _ hz
  rwa [add_zero,← target k s t p hp,Prod.mk.eta] at hh

noncomputable def repair (s : Ks) (p : Fin N) (X : O) :=
  if Many k s p X then X else save (shift k s p)

noncomputable def model (hk : idx ≤ k) (s : Ks) (p : Fin N) : ProbComp O :=
  repair k s p <$> joint k hk s p

theorem model_support (hk : idx ≤ k) (s : Ks) (p : Fin N)
    (X : O) (hX : X ∈ support (model k hk s p)) : Many k s p X := by
  rw [model,support_map] at hX
  obtain ⟨X,_,rfl⟩ := hX
  unfold repair
  split
  · assumption
  exact default_many k s p

theorem paid (hk : idx ≤ k) (hr : ProjectionFibers.Room k) (h2 : 2 ≤ k)
    (s : Ks) (p : Fin N) (D : ViewObserver k) :
    |score (joint k hk s p) D - score (model k hk s p) D| ≤ residual k := by
  simp only [score,model,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    LawfulMonad.pure_bind,PartialSearch.event]
  refine (NativeAux.abs_average _ _ _).trans
    (le_trans (support_mono _ fun X _ ↦ ?_) (numerous k hk hr h2 s p))
  have h (Z : O) : Pr[= true | D Z].toReal ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg,(ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one).trans_eq
      ENNReal.toReal_one⟩
  by_cases hh : Many k s p X
  · simp [repair,hh,flag]
  rw [show flag (¬ Many k s p X) = 1 by simp [flag,hh]]
  obtain ⟨ha,hb⟩ := h X
  obtain ⟨hc,hd⟩ := h (repair k s p X)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end

/-! ## A comparison for all polynomial observers selected separately by secret -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "orig" => fixedRealView (p := pub) (native k) (fresh k)

def actual (s : Ks) := save <$> orig s

theorem actual_score (s : Ks) (p : Fin N) (D : ViewObserver k) :
    score (actual k s) D = score (NativeHints.translated k s (shift k s p)) D := by
  unfold score actual
  rw [probOutput_congr rfl (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (translated_real k s p) D)]

theorem transfer (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (p : Bits (dimension i) → Fin (dimension i))
        (D : Bits (dimension i) → ViewObserver i),
        (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
        (𝔼 s, |score (actual i s) (D s) - score (joint i hk s (p s)) (D s)|) ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := NativeAux.transfer hl P
  refine ⟨ε,hε,?_⟩
  filter_upwards [hh] with i hi
  intro hk p D hD
  simp_rw [fun s ↦ actual_score i s (p s) (D s)]
  exact hi hk (fun s ↦ shift i s (p s)) D hD

theorem simulated (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : atRoot i ≤ i) (p : Bits (dimension i) → Fin (dimension i))
        (D : Bits (dimension i) → ViewObserver i),
        (∀ s, Mixture (StoredParity.Circuit.wires i) (D s) (P.eval i)) →
        (𝔼 s, |score (actual i s) (D s) - score (model i hk s (p s)) (D s)|) ≤ ε i := by
  obtain ⟨ε,hε,hh⟩ := transfer hl P
  refine ⟨_,negligible_ofReal_add hε residual_small,?_⟩
  filter_upwards [hh,ProjectionFibers.room,eventually_ge_atTop 2] with i hi hr h2
  intro hk p D hD
  refine le_trans (b := 𝔼 s, (|score (actual i s) (D s) -
    score (joint i hk s (p s)) (D s)| + residual i)) ?_ ?_
  · exact Finset.expect_le_expect fun s _ ↦
      (abs_sub_le _ _ _).trans (add_le_add le_rfl (paid i hk hr h2 s (p s) (D s)))
  rw [Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add (hi hk p D hD) le_rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.SimultaneousKeys

import FormalProof4FHE.LWE.GSWOneCircularStoredParityTrace
import FormalProof4FHE.LWE.GSWOneCircularSwitchProfileNoise

/-! # Isolating a fresh public row and bounding its sensitivity for any exterior -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Exterior
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Column
open IntervalCover.Circuit.Gates.Decode (unpack)
open scoped Classical

variable (k : ℕ) (D : ViewObserver k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "read" => unpack (native k) (publicSamples k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "E" => ProbComp.sampleIID M (fresh k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "j₀" => Swap.first k
local notation "p" => Profile.Noise.prob (fresh k)
local notation "avg" => Conditional.mean k

def patch (v : View k) (B : AType) (b : R) :=
  save (Local.splice j₀ (read v).1 B,Function.update (read v).2 j₀ b)

def side (s : Secret k) (x : Batch k) := patch k (Conditional.draw k s x) 0 0

def delta : R := PublicBit.bit k j₀

theorem replace (s : Secret k) (x : Batch k) (B : AType) (u : R) :
    patch k (side k s x) B ((binaryEmbed s ᵥ* B) j₀ + u) =
      Conditional.draw k s (Local.splice j₀ x.1 B,Function.update x.2 j₀ u) := by
  simp only [side,patch,Conditional.draw,unpack,readView_storeTranscript]
  apply congrArg (storeTranscript (native k))
  apply Prod.ext
  · ext i l
    by_cases h : l = j₀ <;> simp [Local.splice,h]
  funext l
  by_cases h : l = j₀
  · subst l
    simp [Local.splice,vecMul,dotProduct,Swap.public_zero]
  simp [Local.splice,h,vecMul,dotProduct]

theorem changed (v : View k) (B : AType) (b : R) :
    PublicBit.change k (patch k v B b) = patch k v B (b + delta k) := by
  simp only [PublicBit.change,patch,unpack,readView_storeTranscript,Prod.mk_add_mk,add_zero]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext l
  by_cases h : l = j₀
  · subst l; simp [delta]
  simp [h,PublicBit.bit]

theorem redraw (F : Batch k → ℝ) :
    avg (fun x ↦ 𝔼 B : AType, ∑ u, p u *
      F (Local.splice j₀ x.1 B,Function.update x.2 j₀ u)) = avg F := by
  simp only [Conditional.expand,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  simp only [expectation,ProbComp.sampleIID,
    FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod]
  have h (A : AType) := Profile.Noise.iid j₀ (fresh k)
    (UniformInterval.sample_total _ _ _) (fun e ↦ F (A,e))
  unfold Sketch.Noisy.mass at h
  simp only [Finset.mul_expect,← Finset.expect_sum_comm]
  simp only [Finset.mul_sum]
  conv_lhs => arg 2; ext A; arg 2; ext B; rw [Finset.sum_comm]
  simp_rw [mul_left_comm _ (p _)]
  simp only [Finset.mul_sum] at h
  simp_rw [h]
  exact Local.resample j₀ (fun A : AType ↦ ∑ e : Body k,
    (∏ i, Pr[= e i | fresh k].toReal) * F (A,e))

abbrev Test (l : ℕ) := Matrix (Fin (dimension l)) (Fin (count l)) (ZMod (modulus l)) →
  ZMod (modulus l) → ℝ

noncomputable def test (x : View k) : Test k :=
  fun B b ↦ Sketch.accept (D (patch k x B b))

noncomputable def effect (G : Test k) :=
  Profile.gap j₀ (fun _ ↦ delta k) (fun _ ↦ 0) (Profile.Noise.blur p G)

theorem energy (hk : 1 ≤ k) (G : Test k) (hg : ∀ B b, G B b ∈ Set.Icc (0:ℝ) 1) :
    ∑ s, (effect k G s)^2 ≤ (2:ℝ)^k := by
  have hq : 0 < (modulus k:ℝ) := by exact_mod_cast NeZero.pos _
  have h := Profile.Noise.energy j₀ (fun _ ↦ delta k) (fun _ ↦ 0) p G
    (β := (2:ℝ)^scale k / modulus k) (by positivity)
    (fun b ↦ ⟨ENNReal.toReal_nonneg,Sketch.Noisy.fresh_point k hk b⟩)
    (Profile.Noise.prob_sum _ (UniformInterval.sample_total _ _ _)) hg
  rwa [mul_div_cancel₀ _ hq.ne',scale,pow_succ,mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at h

noncomputable def change (v : View k) :=
  Sketch.accept (D (PublicBit.change k v)) - Sketch.accept (D v)

theorem response (s : Secret k) (x : Batch k) :
    effect k (test k D (side k s x)) s =
      𝔼 B : AType, ∑ u, p u * change k D
        (Conditional.draw k s (Local.splice j₀ x.1 B,Function.update x.2 j₀ u)) := by
  simp only [effect,Profile.gap,Profile.Noise.blur,Profile.pos,add_zero,
    ← Finset.sum_sub_distrib,← mul_sub,test,change,← replace,changed]
  simp_rw [add_right_comm _ (delta k)]

theorem diagonal : PublicBit.gap k D =
    |𝔼 s, avg (fun x ↦ effect k (test k D (side k s x)) s)| := by
  unfold PublicBit.gap ProbComp.boolDistAdvantage
  rw [abs_sub_comm]
  change |Sketch.accept (real (native k) N (publicSamples k) (fresh k) >>= PublicBit.changed k D) - Sketch.accept (real (native k) N (publicSamples k) (fresh k) >>= D)| = _
  rw [Conditional.average,Conditional.average,← Finset.expect_sub_distrib]
  refine congrArg abs ?_
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp_rw [response]
  rw [redraw k (fun x ↦ change k D (Conditional.draw k s x))]
  simp only [Conditional.mean,change,PublicBit.changed,Function.comp_apply,
    mul_sub,Finset.sum_sub_distrib]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Exterior

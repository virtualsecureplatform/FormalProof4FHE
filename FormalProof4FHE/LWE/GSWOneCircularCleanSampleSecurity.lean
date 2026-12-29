import FormalProof4FHE.LWE.GSWOneCircularCleanSampleComparison

/-! # Triangular security via the high bits of one exact inner product -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CleanSample
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)

open IntervalCover.Circuit.Gates.Decode (budget)

open FixedBlock (Blocks)

/-! ## A polynomial guess count and a short residual precision -/

section

open ResponsePad (Steps height)
open OrdinaryChallenge (Covers)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "cost" i:arg => FirstMask.price (aux i) (Nat.choose (aux i) 2) (width (index i))
local notation "w" i:arg => width (index i)
local notation "B" i:arg => narrowPrecision (index i)
local notation "R" i:arg => ZMod (modulus (index i))

def bits (i : ℕ) := Nat.log 2 (2 * narrowPrecision (index i)) + 1
def high : Steps := fun i ↦ (2 : R i)^(bits i + 1)
noncomputable def bound : Polynomial ℕ := 2 * (Polynomial.X+1)^4 + 1

theorem count_bound (i : ℕ) : 2 * B i + 1 ≤ bound.eval i := by
  simp only [bound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer i)) 4))

theorem covers (i : ℕ) : 2 * B i ≤ 2^(bits i) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le

theorem small (i : ℕ) : 2^(bits i + 1) ≤ 4 * bound.eval i := by
  have hp : 0 < 2 * B i := by unfold narrowPrecision scale; positivity
  have he := Nat.pow_log_le_self 2 hp.ne'
  have hc := count_bound i
  rw [bits,pow_succ,pow_succ]
  omega

theorem enough : ∀ᶠ i in atTop,
    bits i < w i ∧ bits i+1 ≤ w i - w i/3 := by
  filter_upwards [IntervalTriangle.enough,
    FreeSet.growing.eventually (eventually_ge_atTop 6),eventually_ge_atTop 7] with i he hr hi
  have hb : bits i ≤ w i/3+2 := by
    have hx : 2 * B i ≤ 2^(w i/3+1) := by rw [pow_succ']; omega
    have hp : 0 < 2 * B i := by unfold narrowPrecision scale; positivity
    exact Nat.succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.pow_log_le_self 2 hp.ne').trans hx))
  have hw : 3 ≤ w i/3 := by
    have hp := IntervalTriangle.power i 1 (by omega) hr
    rw [pow_one] at hp
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (le_trans (by change 2^3 ≤ i+1; omega) hp)
  omega

theorem divides : ∀ᶠ i in atTop, high i ∣ height i := by
  filter_upwards [enough] with i hi
  exact pow_dvd_pow _ hi.2

theorem budget_bound (i : ℕ) (P : Polynomial ℕ) :
    cost i + P.eval i ≤ (FirstMask.budget P).eval i := by
  have h := FirstMask.bound i P
  unfold FirstMask.gates at h
  omega

end

/-! ## High digits of a noiseless LWE challenge in the triangular game -/

section

open ResponsePad (Steps height)
open OrdinaryChallenge (Covers)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "Cols" i:arg => Fin (Nat.choose (aux i) 2)
local notation "regular" => OuterLWE.Secure index aux
local notation "bare" i:arg U:arg c:arg => fresh c (narrow (index i)) (IntervalOrdinary.correction i)
  (U i) (pure 0)

def Game (U : Blocks) (H : Steps) := ∀ P : Polynomial ℕ,
  ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
    ∀ᶠ i in atTop, 0 ≤ δ i ∧ ∀ c : Cols i, c.val = 0 →
      ResponsePad.Protected (bare i U c) (H i) c (P.eval i) (δ i)

theorem of_noisy (U : Blocks) (hu : Covers U) (H : Steps)
    (hh : ∀ᶠ i in atTop, high i ∣ H i) (hs : ResponsePad.Game U H) : Game U H := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget P)
  refine ⟨_,scaled bound hd,?_⟩
  filter_upwards [enough,hu,hh,ht] with i hi hc hv hx
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hx.1,fun c h₀ F hf ↦ ?_⟩
  rw [transfer c _ _ _ hi.1 (covers i) hv (narrow_support_bound _)
    (fun s ↦ FixedBlock.clean i (U i) s c (hc c h₀))]
  exact mul_le_mul (by exact_mod_cast count_bound i)
    (hx.2 c h₀ _ (budget (fit c _ hf) (budget_bound i P))) (abs_nonneg _) (Nat.cast_nonneg _)

theorem to_noisy (U : Blocks) (hu : Covers U) (H : Steps) (hs : Game U H) :
    ResponsePad.Game U H := by
  intro P
  obtain ⟨δ,hd,ht⟩ := hs (FirstMask.budget P)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hu,ht] with i hi hx
  refine ⟨hx.1,fun c h₀ F hf ↦ ?_⟩
  rw [reinsert c _ _ _ (H i) (fun s ↦ FixedBlock.clean i (U i) s c (hi c h₀))]
  exact hx.2 c h₀ _ (budget (jitter_fit c _ hf) (budget_bound i P))

theorem game_iff (U : Blocks) (hu : Covers U) (H : Steps)
    (hh : ∀ᶠ i in atTop, high i ∣ H i) :
    ResponsePad.Game U H ↔ Game U H := ⟨of_noisy U hu H hh,to_noisy U hu H⟩

theorem triangle_iff (hl : regular) : IntervalTriangle.Private ↔ Game FixedBlock.logBlock high :=
  (ResponsePad.private_iff hl _ _ divides (Polynomial.X+1) (by
    refine Eventually.of_forall fun i ↦ ?_
    rw [FixedBlock.logBlock,FixedBlock.card,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans
      (Nat.pow_log_le_self 2 (Nat.succ_ne_zero i)))).trans
        (game_iff _ ResponsePad.ordinary_first _ (Eventually.of_forall fun _ ↦ dvd_refl _))

theorem at_height (hl : regular) : IntervalTriangle.Private ↔ Game FixedBlock.logBlock height :=
  (ResponsePad.logarithmic hl height fun _ ↦ dvd_refl _).trans
    (game_iff _ ResponsePad.ordinary_first _ divides)

theorem full (hl : regular) {U : Blocks} (hu : Covers U) {H : Steps}
    (hh : ∀ᶠ i in atTop, H i ∣ height i) (hs : Game U H) : Full :=
  ResponsePad.full hl hh (to_noisy _ hu H hs)

theorem sparse (hl : regular) (hs : Game FixedBlock.front high) : Full :=
  full hl FixedBlock.delayed_first divides hs

end

end FormalProof4FHE.LWE.GSWOneCircular.CleanSample

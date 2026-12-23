import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstProbeList

/-! # Validation on hidden coordinates with arbitrary exterior data -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret)
open scoped Classical


open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Restriction
open Correction.Affine (Body)
open Correction.Affine.Rigidity.Public (verify)
open IntervalCover.Circuit.Gates.Validation (checkPoly check_eval deterministic)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (point_mix)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)

def validator : ViewObserver k := fun v ↦ pure (verify k f v)

theorem validator_size (P : Polynomial ℕ) (hf : Fits k f (P.eval k)) :
    Within (checkPoly P) k (validator k f) := by
  unfold Within
  rw [check_eval]
  exact point_mix k (deterministic g PP (show modulus k = 2^width k by unfold modulus; rfl)
    (wideRadius k) hf)

theorem random_body (hk : 2 ≤ k) (X : Batch k) :
    Pr[= true | ($ᵗ Body k) >>= fun u ↦ validator k f (save (X.1,X.2+u))].toReal ≤
      (1/2:ℝ)^k := by
  let F : View k → ProbComp (Secret k) := fun v ↦ pure (f v)
  have he : evalDist (($ᵗ Body k) >>= fun u ↦ validator k f (save (X.1,X.2+u))) =
      evalDist (($ᵗ Body k) >>= fun u ↦ validate g PP (wideRadius k) F (save (X.1,u))) := by
    simp only [validate,F,map_pure,validator,verify]
    exact evalDist_bind_bijective_uniform_cross (Equiv.addLeft X.2)
      (Equiv.addLeft X.2).bijective (fun u ↦ validator k f (save (X.1,u)))
  rw [probOutput_congr rfl he,BlockBinary.probOutput_bind_uniform_fintype_toReal]
  refine le_trans ?_ (StoredParity.margin k hk)
  simp only [Body,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.sum_le_sum fun b _ ↦ StoredParity.point g PP (wideRadius k) F (X.1,b)).trans ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun s _ ↦ StoredParity.window g PP (wideRadius k) X.1 s).trans ?_
  simp [Bits,Security.count]

variable {r : ℕ → ℕ} (e : LayoutAt r k) (z : Batch k)
local notation "L" => HalfAt r k

noncomputable def response (t : L) (s : Bits (r k)) :=
  Extrapolate.score (Twin.fixed (fresh k) M s)
    (onHalf g PP (validator k f) e (pad e t + z))

set_option maxHeartbeats 500000 in
theorem random_response (hk : 2 ≤ k) (s : Bits (r k)) :
    (𝔼 u : Body k, response k f e z (0,u) s) ≤ (1/2:ℝ)^k := by
  have hp (u : Body k) : pad e ((0,u) : L) = ((0,u) : Batch k) := by
    refine Prod.ext ?_ rfl
    ext i j
    change Sum.elim (0 : Masks (modulus k) (r k) M)
      (0 : Masks (modulus k) (N-r k) M) (e.symm i) j = 0
    cases e.symm i <;> rfl
  have he (u : Body k) (x : L) :
      onHalf g PP (validator k f) e (pad e (0,u) + z) x =
        validator k f (save ((pad e x+z).1,(pad e x+z).2+u)) := by
    simp only [onHalf,Tangent.Clique.Direct.Reorder.Block.Fixed.shifted,liftObserver,hp,add_comm ((0,u) : Batch k),← add_assoc]
    exact congrArg (fun y ↦ validator k f (save y)) (Prod.ext (add_zero _) rfl)
  simp only [response,Extrapolate.score,show ∀ u : Body k,
      onHalf g PP (validator k f) e (pad e (0,u)+z) =
        fun x ↦ validator k f (save ((pad e x+z).1,(pad e x+z).2+u)) from
      fun u ↦ funext (he u)]
  rw [← StoredParity.average,probOutput_congr rfl (evalDist_bind_bind_swap _ _ _),
    PartialSearch.event]
  conv_rhs => rw [← expectation_const (Twin.fixed (fresh k) M s) ((1/2:ℝ)^k)]
  exact Span.mono_E _ (fun x ↦ random_body k f hk (pad e x+z))

theorem menu_small (P Q : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (ε j)) ∧
      ∀ j, 2 ≤ j → ∀ F : Guess j, Fits j F (P.eval j) → ∀ (E : LayoutAt r j)
        (Z : Batch j) (t : Fin (Q.eval j) → HalfAt r j)
        (pick : Bits (r j) → Fin (Q.eval j)),
        (𝔼 s, response j F E Z (t (pick s)) s) ≤ ε j := by
  obtain ⟨δ,hd,hu⟩ := uniform_menu (checkPoly P) Q hl
  refine ⟨fun j ↦ (1/2:ℝ)^j + (δ j + δ j),
    negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      (negligible_ofReal_add hd hd),?_⟩
  intro j hj F hf E Z t pick
  let D := validator j F
  have hm := hu j D (validator_size j F P hf) E (fun _ ↦ Z)
  let a := fun u : Body j ↦ 𝔼 s, response j F E Z (0,u) s
  have hv : (𝔼 u, a u) ≤ (1/2:ℝ)^j := by
    unfold a
    rw [Finset.expect_comm]
    exact Finset.expect_le Finset.univ_nonempty fun s _ ↦ random_response j F E Z hj s
  refine le_trans ?_ (add_le_add hv le_rfl)
  rw [← Finset.expect_const (s := Finset.univ (α := Body j)) Finset.univ_nonempty (δ j + δ j),
    ← Finset.expect_add_distrib]
  apply Finset.le_expect Finset.univ_nonempty
  intro u _
  refine le_trans ?_ (add_le_add le_rfl (add_le_add (hm t pick) (hm (fun _ ↦ (0,u)) pick)))
  unfold a
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  have h1 := le_abs_self (diff j D E Z (t (pick s)) s)
  have h2 := neg_le_abs (diff j D E Z (0,u) s)
  unfold diff sensitivity at *
  unfold response
  dsimp only [D] at *
  linarith only [h1,h2]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

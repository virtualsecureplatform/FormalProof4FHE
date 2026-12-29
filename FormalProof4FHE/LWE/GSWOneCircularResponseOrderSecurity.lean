import FormalProof4FHE.LWE.GSWOneCircularResponseOrderRoutes

/-! # Statistical security from a route to the gadget levels -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding mass
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW

open DigitSlice (Noises)
open IntervalBits (out)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "W" => width k
local notation "offer" => ViewObserver k
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "plan" => Fin (count k) → ℕ
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "rule" => (Fin (count k) → ℕ) → Fin (count k) → ℕ → Prop

theorem restricted {B C : rule} {d e : plan} (hr : Route k B d e)
    (hb : ∀ r c j, r c = j+1 → j < W → B r c j → C r c j)
    (hd : d ≤ fun _ ↦ W) : Route k C d e := by
  induction hr with
  | done => exact .done _
  | @next r e c j ht hv _ ih =>
    have hh : j < W := by rw [Nat.lt_iff_add_one_le,← ht]; exact hd c
    refine .next ht (hb _ _ _ ht hh hv) (ih ?_)
    intro t
    by_cases he : t = c
    · simpa [he] using hh.le
    simpa [he] using hd t

theorem by_code {D : offer} {h : ℕ} {e : plan}
    (hr : Route k (Compress k (out k D) h) (fun _ ↦ W) e) :
    Route k (Charged k (out k D) h) (fun _ ↦ W) e :=
  ranked k (restricted k hr (fun _ _ _ _ hj hv ↦ compress k hj hv) le_rfl)

theorem by_protocol {F : Fun} {h : ℕ} {e : plan}
    (hr : Route k (Interactive k F h) (fun _ ↦ W) e) :
    Route k (Charged k F h) (fun _ ↦ W) e :=
  restricted k hr (fun _ _ _ hd hj hv ↦ interactive k hd hj hv) le_rfl

theorem always {B : rule} (hb : ∀ (d : plan), stop k ≤ d → d ≤ (fun _ ↦ W) →
    ∀ (i : Fin N) (a : Fin (N+1)) (l : Level) (j : ℕ),
      d (levelRow k (i,a) l) = j+1 → l.val ≤ j → j < W → B d (levelRow k (i,a) l) j) :
    Route k B (fun _ ↦ W) (stop k) := by
  apply path k (fits k)
  intro r he hd ht
  have hex : ∃ c, stop k c < r c := by
    by_contra! hn
    exact ht (le_antisymm hn he)
  obtain ⟨c,hc⟩ := hex
  suffices ∀ t, stop k t < r t → ∃ c j, r c = j+1 ∧ stop k c ≤ j ∧ B r c j from this c hc
  intro t
  apply NativePad.columns k (P := fun x ↦ stop k x < r x →
    ∃ c j, r c = j+1 ∧ stop k c ≤ j ∧ B r c j) _ _ t
  · intro i hi
    rw [public_kept] at hi
    exact (not_lt_of_ge (hd _) hi).elim
  intro i a l hl
  let u := levelRow k (i,a) l
  have hw : r u ≤ W := hd u
  rw [level] at hl
  change l.val < r u at hl
  have hz : r u = r u - 1 + 1 := by omega
  refine ⟨u,r u-1,hz,?_,hb r he hd i a l _ hz (by omega) (by omega)⟩
  rw [level k i a l]
  omega

end

noncomputable def budget : Polynomial ℕ := rowPolynomial * (Polynomial.X+1)^2

theorem budget_eval (k : ℕ) : budget.eval k = count k * width k := by
  rw [budget,Polynomial.eval_mul,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X]
  rfl

abbrev toll (k : ℕ) := width (FreeSet.index k)

theorem security (χ : Noises) (D : Observers)
    (hf : ∀ᶠ k in atTop,
      Route k (Charged k (out k (D k)) (toll k)) (fun _ ↦ width k) (stop k)) :
    DigitSlice.Secure χ D := by
  apply DigitErase.family χ D budget toll FreeSet.decay
  filter_upwards [hf] with k hk
  rw [budget_eval]
  exact ⟨_,complete k _ le_rfl,full k hk⟩

theorem rank (χ : Noises) (D : Observers)
    (hf : ∀ᶠ k in atTop,
      Route k (ByRank k (out k (D k)) (toll k)) (fun _ ↦ width k) (stop k)) :
    DigitSlice.Secure χ D := security χ D (hf.mono fun k hk ↦ ranked k hk)

theorem code (χ : Noises) (D : Observers)
    (hf : ∀ᶠ k in atTop,
      Route k (Compress k (out k (D k)) (toll k)) (fun _ ↦ width k) (stop k)) :
    DigitSlice.Secure χ D := security χ D (hf.mono fun k hk ↦ by_code k hk)

theorem protocol (χ : Noises) (D : Observers)
    (hf : ∀ᶠ k in atTop,
      Route k (Interactive k (out k (D k)) (toll k)) (fun _ ↦ width k) (stop k)) :
    DigitSlice.Secure χ D := security χ D (hf.mono fun k hk ↦ by_protocol k hk)

end FormalProof4FHE.LWE.GSWOneCircular.ResponseOrder

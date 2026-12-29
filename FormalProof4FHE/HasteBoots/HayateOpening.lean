module
public import FormalProof4FHE.HasteBoots.HayateBatchFold

@[expose] public section
/-!
# Row binding for unmasked LiftWHIR and shared-root WHIR

The two verifiers use different samplers. Shared-root WHIR uses powers of one
challenge. LiftWHIR uses a fresh field coefficient for each physical row,
followed by two independent coefficients for the DEEP claims. This module
reduces vector binding at the BatchFold point to soundness of the scalar WHIR
continuation on the combined row. The source bank is fixed throughout.
-/
namespace FormalProof4FHE.HasteBoots.HayateOpening

open WhirBatchFold (Bank bind)
open WhirSharedSumcheck (dot fold)
open WhirAuxLinear (combine)
open Protocol16VirtualAndQromSecurity (batchFold_average batchFold_power_transition)
open HayateBatchFold (Strategy Requests)
open WhirSoundness (epsBatch)
open Protocol15BatchSecurity (epsBatchFoldSparse)
open scoped Classical
noncomputable section

variable {E : Type} [Field E] {r s m q width : ℕ}

section Uniform
variable {A : Type} [Fintype A] [Nonempty A]

def mean (f : A → ℚ) : ℚ := (∑ a, f a) / Fintype.card A

theorem mean_le {f : A → ℚ} {u : ℚ} (h : ∀ a, f a ≤ u) : mean f ≤ u := by
  apply (div_le_iff₀ (by positivity : (0 : ℚ) < Fintype.card A)).mpr
  refine (Finset.sum_le_sum (fun a _ => h a)).trans ?_
  simp [mul_comm]

theorem mean_nonneg {f : A → ℚ} (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f :=
  div_nonneg (Finset.sum_nonneg (fun i _ => h i)) (by positivity)

variable [Fintype E]

/-- Translate every solution by a one-dimensional direction. Injectivity of
    the value increment makes the translated copies disjoint. -/
private theorem shift_bound [AddCommGroup A] (f : A → E) (move : E → A)
    (g : E → E) (inj : Function.Injective g)
    (shift : ∀ x t, f (x + move t) = f x + g t) :
    ((Finset.univ.filter (fun a => f a = 0)).card : ℚ) / Fintype.card A ≤
      1 / (Fintype.card E : ℚ) := by
  let roots := Finset.univ.filter (fun a => f a = 0)
  let code : (↥roots × E) → A := fun z => z.1.val + move z.2
  have hc : Function.Injective code := by
    rintro ⟨⟨x, hx⟩, u⟩ ⟨⟨y, hy⟩, v⟩ h
    change x + move u = y + move v at h
    have eq := congrArg f h
    rw [shift, shift, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2,
      zero_add, zero_add] at eq
    obtain rfl := inj eq
    obtain rfl := add_right_cancel h
    rfl
  have hcard := Fintype.card_le_of_injective code hc
  rw [Fintype.card_prod, Fintype.card_coe] at hcard
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hcard

/-- A nonzero vector is orthogonal to at most a 1/card(E) fraction of all
    independent row coefficients. -/
theorem row_bound (e : Fin r → E) (hne : ∃ i, e i ≠ 0) :
    ((Finset.univ.filter (fun v : Fin r → E => (∑ i, v i * e i) = 0)).card : ℚ) /
      Fintype.card (Fin r → E) ≤ 1 / (Fintype.card E : ℚ) := by
  obtain ⟨j, hj⟩ := hne
  refine shift_bound _ (fun t i => if i = j then t else 0) (fun t => t * e j)
    (fun _ _ eq => mul_right_cancel₀ hj eq) ?_
  intro v t
  simp [add_mul, Finset.sum_add_distrib, ite_mul]

/-- After a nonzero evaluation discrepancy survives the row fold, arbitrary
    DEEP discrepancies cannot cancel it except on an affine line. -/
theorem deep_bound (a b c : E) (ha : a ≠ 0) :
    ((Finset.univ.filter (fun g : E × E => a + g.1 * b + g.2 * c = 0)).card : ℚ) /
      Fintype.card (E × E) ≤ 1 / (Fintype.card E : ℚ) := by
  by_cases hb : b = 0
  · by_cases hc : c = 0
    · simp [hb, hc, ha]
    · refine shift_bound _ (fun t => (0, t)) (fun t => t * c)
        (fun _ _ eq => mul_right_cancel₀ hc eq) ?_
      intro g t
      change a + (g.1 + 0) * b + (g.2 + t) * c = _
      ring
  · refine shift_bound _ (fun t => (t, 0)) (fun t => t * b)
      (fun _ _ eq => mul_right_cancel₀ hb eq) ?_
    intro g t
    change a + (g.1 + t) * b + (g.2 + 0) * c = _
    ring

/-- Two independent DEEP batching coefficients. The two DEEP errors may
    even depend on the vector v, provided they are fixed before g. -/
theorem lift_fold_bound (e : Fin r → E) (hne : ∃ i, e i ≠ 0)
    (b c : (Fin r → E) → E) (cost : (Fin r → E) → E × E → ℚ)
    (h1 : ∀ v g, cost v g ≤ 1) {ε : ℚ} (hε : 0 ≤ ε)
    (cont : ∀ v g, (∑ i, v i * e i) + g.1 * b v + g.2 * c v ≠ 0 → cost v g ≤ ε) :
    mean (fun v => mean (cost v)) ≤ 2 / (Fintype.card E : ℚ) + ε := by
  refine (batchFold_average (fun v : Fin r → E => (∑ i, v i * e i) = 0)
    (fun v => mean (cost v)) (1 / (Fintype.card E : ℚ) + ε) (by positivity)
    (fun v _ => mean_le (h1 v)) ?_).trans ?_
  · intro v hv
    refine (batchFold_average (fun g : E × E =>
      (∑ i, v i * e i) + g.1 * b v + g.2 * c v = 0) (cost v) ε hε
      (fun g _ => h1 v g) (cont v)).trans ?_
    exact add_le_add_left (deep_bound _ (b v) (c v) hv) _
  · refine (add_le_add_left (row_bound e hne) _).trans ?_
    exact le_of_eq (by ring)

theorem plain_fold_bound (e : Fin r → E) (hne : ∃ i, e i ≠ 0)
    (cost : E → ℚ) (h1 : ∀ x, cost x ≤ 1) {ε : ℚ} (hε : 0 ≤ ε)
    (cont : ∀ x, combine e x ≠ 0 → cost x ≤ ε) :
    mean cost ≤ (r : ℚ) / Fintype.card E + ε := by
  have hroot : ((Finset.univ.filter (fun x => combine e x = 0)).card : ℚ) /
      Fintype.card E ≤ (r : ℚ) / Fintype.card E := by
    simpa only [combine, mul_comm] using! batchFold_power_transition e hne
  exact (batchFold_average _ cost ε hε (fun x _ => h1 x) cont).trans (add_le_add_left hroot _)

end Uniform

/-! The low address bit is consumed first. This gives the equality weights
    used by build_eq_table and the specialization at repeated squares in
    build_pow_eq_table. -/
def weights : List E → ℕ → E
  | [], j => if j = 0 then 1 else 0
  | x :: xs, j => weights xs (j / 2) * (if j % 2 = 0 then 1 - x else x)

theorem weights_even (xs : List E) (x : E) (j : ℕ) :
    weights (x :: xs) (2*j) = weights xs j * (1-x) := by
  simp [weights]

theorem weights_odd (xs : List E) (x : E) (j : ℕ) :
    weights (x :: xs) (2*j+1) = weights xs j * x := by
  simp [weights, show (2*j+1)/2 = j by omega, show (2*j+1)%2 = 1 by omega]

def evals (rows : Bank E r) (xs : List E) : Fin r → E := fun i => bind xs rows i 0

theorem dot_weights (rows : Bank E r) (i : Fin r) (xs : List E) :
    dot (2 ^ xs.length) (rows i) (weights xs) = evals rows xs i := by
  induction xs generalizing rows with
  | nil => simp [dot, weights, evals, WhirBatchFold.bind]
  | cons x xs ih =>
    change _ = evals (WhirBatchFold.step rows x) xs i
    rw [← ih, List.length_cons, pow_succ', dot, WhirSharedSumcheck.pair, dot]
    apply Finset.sum_congr rfl
    intro j _
    rw [weights_even, weights_odd]
    simp only [WhirBatchFold.step, fold]
    ring

def restrict : List E → (ℕ → E) → ℕ → E
  | [], a => a
  | x :: xs, a => restrict xs (fold a x)

/-- The scale in the verifier's final_cube callback. -/
def prefixScale : List E → List E → E
  | a :: as, b :: bs => (a*b + (1-a)*(1-b)) * prefixScale as bs
  | _, _ => 1

private theorem restrict_mul (xs : List E) (k : E) (a : ℕ → E) :
    restrict xs (fun i => k * a i) = fun i => k * restrict xs a i := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    have h : fold (fun i => k * a i) x = fun i => k * fold a x i := by
      funext i
      unfold fold
      ring
    rw [restrict, h, ih, restrict]

/-- After checking the dimensions, the verifier can compute just the remaining
    cube and the prefix scale. The result is exact for every split. -/
theorem final_cube (point xs : List E) (h : xs.length ≤ point.length) :
    restrict xs (weights point) = fun i =>
      prefixScale point xs * weights (point.drop xs.length) i := by
  induction xs generalizing point with
  | nil => cases point <;> simp [restrict, prefixScale]
  | cons x xs ih =>
    cases point with
    | nil => simp at h
    | cons a as =>
      have hf : fold (weights (a :: as)) x =
          fun i => (a*x + (1-a)*(1-x)) * weights as i := by
        funext i
        rw [fold, weights_even, weights_odd]
        ring
      rw [restrict, hf, restrict_mul, ih as (by simpa using h)]
      simp [prefixScale, mul_assoc]

def squares (z : E) : ℕ → List E
  | 0 => []
  | n+1 => z :: squares (z*z) n

theorem squares_length (z : E) (d : ℕ) : (squares z d).length = d := by
  induction d generalizing z with
  | zero => rfl
  | succ n ih => simp [squares, ih]

def linear (v : Fin r → E) (a : Bank E r) : ℕ → E := fun i => ∑ j, v j * a j i

theorem dot_linear (v : Fin r → E) (rows : Bank E r) (n : ℕ) (w : ℕ → E) :
    dot n (linear v rows) w = ∑ j, v j * dot n (rows j) w := by
  simp only [dot, linear, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem plain_difference (rows : Bank E r) (xs : List E) (opened : Fin r → E) (z : E) :
    combine opened z - dot (2 ^ xs.length) (linear (fun i => z^i.val) rows) (weights xs) =
      combine (opened - evals rows xs) z := by
  rw [dot_linear]
  simp only [combine, dot_weights, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Sampled points z and their claimed row evaluations. The first reply
    cannot depend on the second point. -/
structure Deep (E : Type) (r : ℕ) where
  first : E → Fin r → E
  second : E → E → Fin r → E

def deepWeight (d : ℕ) (z : E) := weights (squares z d)

def liftWeight (xs : List E) (z g : E × E) : ℕ → E :=
  fun i => weights xs i + g.1 * deepWeight xs.length z.1 i +
    g.2 * deepWeight xs.length z.2 i

def liftClaim (opened : Fin r → E) (deep : Deep E r) (z : E × E)
    (v : Fin r → E) (g : E × E) : E :=
  (∑ i, v i * opened i) + g.1 * (∑ i, v i * deep.first z.1 i) +
    g.2 * (∑ i, v i * deep.second z.1 z.2 i)

def deepResidual (rows : Bank E r) (d : ℕ) (z : E) (claimed v : Fin r → E) : E :=
  (∑ i, v i * claimed i) - dot (2 ^ d) (linear v rows) (deepWeight d z)

/-- Only the scalar dot product of the combined source and combined weights
    remains for the WHIR continuation. -/
theorem lift_difference (rows : Bank E r) (xs : List E) (opened : Fin r → E)
    (deep : Deep E r) (z : E × E) (v : Fin r → E) (g : E × E) :
    liftClaim opened deep z v g - dot (2 ^ xs.length) (linear v rows) (liftWeight xs z g) =
      (∑ i, v i * (opened i - evals rows xs i)) +
      g.1 * deepResidual rows xs.length z.1 (deep.first z.1) v +
      g.2 * deepResidual rows xs.length z.2 (deep.second z.1 z.2) v := by
  have hw : dot (2 ^ xs.length) (linear v rows) (liftWeight xs z g) =
      (∑ i, v i * evals rows xs i) +
      g.1 * dot (2 ^ xs.length) (linear v rows) (deepWeight xs.length z.1) +
      g.2 * dot (2 ^ xs.length) (linear v rows) (deepWeight xs.length z.2) := by
    have base := dot_linear v rows (2 ^ xs.length) (weights xs)
    simp_rw [dot_weights] at base
    rw [← base]
    simp only [dot, liftWeight, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hw]
  simp only [liftClaim, deepResidual, mul_sub, Finset.sum_sub_distrib]
  ring

private theorem mean_add {A : Type} [Fintype A] (f g : A → ℚ) :
    mean (fun x => f x + g x) = mean f + mean g := by
  rw [mean, Finset.sum_add_distrib, add_div]
  rfl

/-- The prover fixes the physical values before the power batching challenge.
    The continuation includes the remaining scalar WHIR proof and verification. -/
structure Plain (E : Type) (r : ℕ) where
  send : E → E → List E → E × E
  opened : E → E → List E → Fin r → E
  cost : E → E → List E → E → ℚ
  prob : ∀ γ ρ xs z, 0 ≤ cost γ ρ xs z ∧ cost γ ρ xs z ≤ 1

variable [Fintype E]

namespace Plain

variable (p : Plain E r)

def strategy : Strategy E r where
  send := p.send
  opened := p.opened
  check γ ρ xs := mean (p.cost γ ρ xs)
  prob γ ρ xs :=
    ⟨mean_nonneg (fun z => (p.prob γ ρ xs z).1), mean_le (fun z => (p.prob γ ρ xs z).2)⟩

def correct (rows : Bank E r) (γ ρ : E) (xs : List E) (z : E) : Prop :=
  combine (p.opened γ ρ xs) z =
    dot (2 ^ xs.length) (linear (fun i => z^i.val) rows) (weights xs)

/-- Probability of accepting a false scalar claim, averaged over η. -/
def scalarFailure (rows : Bank E r) (γ ρ : E) (xs : List E) : ℚ :=
  mean fun z => if p.correct rows γ ρ xs z then 0 else p.cost γ ρ xs z

theorem binding (rows : Bank E r) (d : ℕ) {ε : ℚ}
    (hs : ∀ γ ρ xs, xs.length = d → p.scalarFailure rows γ ρ xs ≤ ε) :
    Requests.Binding p.strategy rows d ((r : ℚ) / Fintype.card E + ε) := by
  intro γ ρ xs hd wrong
  let e := p.opened γ ρ xs - evals rows xs
  have ne : ∃ i, e i ≠ 0 := by
    by_contra! h
    exact wrong (funext fun i => sub_eq_zero.mp (h i))
  let hit := fun z => if p.correct rows γ ρ xs z then p.cost γ ρ xs z else 0
  have cancel := plain_fold_bound e ne hit
    (fun z => by unfold hit; split; exact (p.prob γ ρ xs z).2; norm_num) (le_refl 0)
    (fun z hn => by
      unfold hit
      split
      · rename_i h
        exact False.elim (hn ((plain_difference rows xs (p.opened γ ρ xs) z).symm.trans
          (sub_eq_zero.mpr h)))
      · exact le_rfl)
  rw [add_zero] at cancel
  have split_cost : p.strategy.check γ ρ xs = mean hit + p.scalarFailure rows γ ρ xs := by
    unfold scalarFailure
    rw [← mean_add]
    change mean (p.cost γ ρ xs) = _
    congr 1
    funext z
    unfold hit
    split <;> simp [*]
  rw [split_cost]
  exact add_le_add cancel (hs γ ρ xs hd)

theorem sound (req : Requests E s m r q width) (rows : Bank E r) (d : ℕ)
    (bad : req.claims ≠ req.values rows d) {ε : ℚ} (hε : 0 ≤ ε)
    (hs : ∀ γ ρ xs, xs.length = d → p.scalarFailure rows γ ρ xs ≤ ε) :
    req.acceptance p.strategy d ≤ epsBatch q width (Fintype.card E) +
      epsBatchFoldSparse m d (Fintype.card E) + ((r : ℚ) / Fintype.card E + ε) :=
  req.sound _ rows d bad (by positivity) (p.binding rows d hs)

end Plain

/-- The timing of the DEEP replies is part of the type. The distribution of
    subsequent verification may depend on the full transcript. -/
structure Lifted (E : Type) (r : ℕ) where
  send : E → E → List E → E × E
  opened : E → E → List E → Fin r → E
  deep : E → E → List E → Deep E r
  cost : E → E → List E → E × E → (Fin r → E) → E × E → ℚ
  prob : ∀ γ ρ xs z v g, 0 ≤ cost γ ρ xs z v g ∧ cost γ ρ xs z v g ≤ 1

namespace Lifted

variable (p : Lifted E r)

def strategy : Strategy E r where
  send := p.send
  opened := p.opened
  check γ ρ xs := mean fun z => mean fun v => mean (p.cost γ ρ xs z v)
  prob γ ρ xs := by
    constructor
    · exact mean_nonneg (fun z => mean_nonneg (fun v => mean_nonneg
        (fun g => (p.prob γ ρ xs z v g).1)))
    · exact mean_le (fun z => mean_le (fun v => mean_le
        (fun g => (p.prob γ ρ xs z v g).2)))

def correct (rows : Bank E r) (γ ρ : E) (xs : List E) (z : E × E)
    (v : Fin r → E) (g : E × E) : Prop :=
  liftClaim (p.opened γ ρ xs) (p.deep γ ρ xs) z v g =
    dot (2 ^ xs.length) (linear v rows) (liftWeight xs z g)

/-- This is an average over the DEEP points, row coefficients and both
    batching challenges. The scalar proof need not be sound pointwise. -/
def scalarFailure (rows : Bank E r) (γ ρ : E) (xs : List E) : ℚ :=
  mean fun z => mean fun v => mean fun g =>
    if p.correct rows γ ρ xs z v g then 0 else p.cost γ ρ xs z v g

theorem binding (rows : Bank E r) (d : ℕ) {ε : ℚ}
    (hs : ∀ γ ρ xs, xs.length = d → p.scalarFailure rows γ ρ xs ≤ ε) :
    Requests.Binding p.strategy rows d (2 / (Fintype.card E : ℚ) + ε) := by
  intro γ ρ xs hd wrong
  let e := p.opened γ ρ xs - evals rows xs
  have ne : ∃ i, e i ≠ 0 := by
    by_contra! h
    exact wrong (funext fun i => sub_eq_zero.mp (h i))
  let hit := fun z v g => if p.correct rows γ ρ xs z v g then p.cost γ ρ xs z v g else 0
  have cancel : mean (fun z => mean fun v => mean (hit z v)) ≤ 2 / (Fintype.card E : ℚ) := by
    apply mean_le
    intro z
    let deep := p.deep γ ρ xs
    have h := lift_fold_bound e ne (deepResidual rows xs.length z.1 (deep.first z.1))
      (deepResidual rows xs.length z.2 (deep.second z.1 z.2)) (hit z)
      (fun v g => by unfold hit; split; exact (p.prob γ ρ xs z v g).2; norm_num) (le_refl 0)
      (fun v g hn => by
        unfold hit
        split
        · rename_i ok
          exact False.elim (hn ((lift_difference rows xs (p.opened γ ρ xs) deep z v g).symm.trans
            (sub_eq_zero.mpr ok)))
        · exact le_rfl)
    rwa [add_zero] at h
  refine le_trans (le_of_eq ?_) (add_le_add cancel (hs γ ρ xs hd))
  unfold scalarFailure
  rw [← mean_add]
  change mean (fun z => mean fun v => mean (p.cost γ ρ xs z v)) = _
  congr 1
  funext z
  rw [← mean_add]
  congr 1
  funext v
  rw [← mean_add]
  congr 1
  funext g
  unfold hit
  split <;> simp [*]

theorem sound (req : Requests E s m r q width) (rows : Bank E r) (d : ℕ)
    (bad : req.claims ≠ req.values rows d) {ε : ℚ} (hε : 0 ≤ ε)
    (hs : ∀ γ ρ xs, xs.length = d → p.scalarFailure rows γ ρ xs ≤ ε) :
    req.acceptance p.strategy d ≤ epsBatch q width (Fintype.card E) +
      epsBatchFoldSparse m d (Fintype.card E) + (2 / (Fintype.card E : ℚ) + ε) :=
  req.sound _ rows d bad (by positivity) (p.binding rows d hs)

end Lifted
end
end FormalProof4FHE.HasteBoots.HayateOpening

module
public import VCVio.Quantum.Oracle.ParallelFinding

@[expose] public section
/-!
# Finding a bad Fiat–Shamir transition under a uniform quantum oracle

A bad challenge is specified locally by a prefix and a possible oracle answer.
We construct the reference oracle used by the parallel finding theorem. Its
answers avoid the bad set. The actual oracle is exactly uniform by a finite
involution on pairs of tables. No support or game-hop bound is assumed of the
adversary. This applies to transitions whose local tests are fixed independently
of the Fiat–Shamir oracle. Binding a commitment to such a test is separate.
-/
namespace FormalProof4FHE.HasteBoots.HayateFiatShamir

open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section

section Averages
variable {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

def avg (f : A → ℝ≥0∞) : ℝ≥0∞ :=
  ∑ x, ENNReal.ofReal (1 / (Fintype.card A : ℝ)) * f x

omit [Nonempty A] in
theorem avg_mono {f g : A → ℝ≥0∞} (h : ∀ i, f i ≤ g i) : avg f ≤ avg g :=
  Finset.sum_le_sum (fun i _ => mul_le_mul' le_rfl (h i))

theorem avg_const (c : ℝ≥0∞) : avg (fun _ : A => c) = c := by
  rw [avg, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  simp [nsmul_eq_mul, hc]

theorem avg_le {f : A → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ i, f i ≤ c) : avg f ≤ c :=
  (avg_mono h).trans (avg_const c).le

omit [Nonempty A] [Nonempty B] in
theorem avg_permute (e : (A × B) ≃ (A × B)) (f : A × B → ℝ≥0∞) :
    avg (fun a => avg fun b => f (e (a, b))) = avg (fun a => avg fun b => f (a, b)) := by
  have h := Equiv.sum_comp e (fun p => ENNReal.ofReal (1 / (Fintype.card A : ℝ)) *
    (ENNReal.ofReal (1 / (Fintype.card B : ℝ)) * f p))
  simp only [avg, Finset.mul_sum, Fintype.sum_prod_type] at h ⊢
  exact h

end Averages

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
section Coupling
variable [Nonempty Y]

/-- Bad-answer fraction at one input, with no distribution on the input. -/
def rate (bad : X → Y → Prop) (x : X) : ℝ :=
  ((Finset.univ.filter (bad x)).card : ℝ) / Fintype.card Y

private def exchange (x : X) (p : (X → Y) × Y) : (X → Y) × Y :=
  (Function.update p.1 x p.2, p.1 x)

omit [Fintype X] [Fintype Y] [Nonempty Y] in
private theorem exchange_twice (x : X) : Function.Involutive (exchange (Y := Y) x) := by
  rintro ⟨f, y⟩
  simp [exchange]

/-- Projection of the uniform random table onto an arbitrary coordinate. -/
theorem projection (bad : X → Y → Prop) (x : X) :
    (∑ h : X → Y, ({z | bad z (h z)} : Set X).indicator
      (fun _ => 1 / (Fintype.card (X → Y) : ℝ)) x) = rate bad x := by
  let e := (exchange_twice (Y := Y) x).toPerm
  have sum := Equiv.sum_comp e (fun p => if bad x p.2 then (1 : ℝ) else 0)
  simp only [Fintype.sum_prod_type] at sum
  change (∑ h : X → Y, ∑ _ : Y, if bad x (h x) then (1 : ℝ) else 0) = _ at sum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum,
    ← Finset.sum_filter, mul_one] at sum
  have hc : (Fintype.card (X → Y) : ℝ) ≠ 0 := by positivity
  have hy : (Fintype.card Y : ℝ) ≠ 0 := by positivity
  simp only [Set.indicator, Set.mem_ofPred_eq, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, rate, ← mul_div_assoc, mul_one]
  rw [div_eq_div_iff hc hy, mul_comm _ (Fintype.card Y : ℝ), sum, mul_comm]

private abbrev Ref (bad : X → Y → Prop) := {f : X → Y // ∀ x, ¬ bad x (f x)}

omit [Fintype X] [DecidableEq X] in
private theorem exists_ref (bad : X → Y → Prop) (h : ∀ x, rate bad x < 1) :
    Nonempty (Ref bad) := by
  have ok (x : X) : ∃ y, ¬ bad x y := by
    by_contra! all
    have hx := h x
    have hcard : (Fintype.card Y : ℝ) ≠ 0 := by positivity
    simp [rate, all, hcard] at hx
  choose f hf using ok
  exact ⟨⟨f, hf⟩⟩

private def patch (bad : X → Y → Prop) (g : Ref bad) (f : X → Y) : X → Y :=
  fun x => if bad x (f x) then f x else g.val x

private def swap (bad : X → Y → Prop) (p : Ref bad × (X → Y)) : Ref bad × (X → Y) :=
  (⟨fun x => if bad x (p.2 x) then p.1.val x else p.2 x, by
      intro x
      dsimp only
      split
      · exact p.1.property x
      · assumption⟩,
    patch bad p.1 p.2)

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem patch_bad (bad : X → Y → Prop) (g : Ref bad) (f : X → Y) (x : X) :
    bad x (patch bad g f x) ↔ bad x (f x) := by
  unfold patch
  split
  · rfl
  · simp [*, g.property x]

omit [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] in
private theorem swap_twice (bad : X → Y → Prop) : Function.Involutive (swap bad) := by
  rintro ⟨g, f⟩
  apply Prod.ext
  · apply Subtype.ext
    funext x
    simp only [swap, patch_bad]
    unfold patch
    split <;> rfl
  · funext x
    simp only [swap, patch]
    by_cases hx : bad x (f x) <;> simp [hx, g.property x]

end Coupling

section Quantum
variable [DecidableEq Y] [AddCommGroup Y] {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)

/-- Uniform *actual* oracle and the actual distribution of output leaves of a
    quantum computation. The event may depend on both the function and leaf. -/
def success (win : (X → Y) → (Σ B, W B) → Prop) : ℝ≥0∞ :=
  avg fun f : X → Y => (parallelOracleRuntime f).evalDistMap I adv ρ (win f) {True}

/-- The verifier may replay the prefix from the output leaf. It can use
    the oracle at other phases, including all previous rounds. It must
    select this input before consulting this phase. -/
theorem find {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (bad : X → Y → Prop) (guess : (X → Y) → (Σ B, W B) → X)
    (causal : ∀ f g, (∀ x, (∀ y, ¬ bad x y) → f x = g x) → guess f = guess g)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hbad : ∀ x, rate bad x ≤ ε) :
    success I adv ρ (fun f leaf => bad (guess f leaf) (f (guess f leaf))) ≤
      ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  let : Nonempty (Ref bad) := exists_ref bad (fun x => (hbad x).trans_lt h1)
  let test := fun f : X → Y => (parallelOracleRuntime f).evalDistMap I adv ρ
    (fun leaf => bad (guess f leaf) (f (guess f leaf))) {True}
  have eq := avg_permute (swap_twice bad).toPerm (fun p => test p.2)
  change avg (fun g : Ref bad => avg (fun f => test (patch bad g f))) =
    avg (fun _ : Ref bad => avg test) at eq
  rw [avg_const] at eq
  change avg test ≤ _
  rw [← eq]
  apply avg_le
  intro g
  let hidden := fun f : X → Y => {z | bad z (f z)}
  have bound := Quantum.sum_mul_evalDistMap_mem_parallel_le_of_isPointBound I g.val
    (patch bad g) (fun _ => 1 / (Fintype.card (X → Y) : ℝ)) (by intros; positivity)
    hidden (fun f z hz => ite_eq_right hz) ε h0
    (fun z => (projection bad z).le.trans (hbad z)) hq hQ ρ (guess g.val)
  have same (f : X → Y) : guess (patch bad g f) = guess g.val := by
    apply causal
    intro x hx
    exact ite_eq_right (hx (f x))
  unfold avg test
  simp_rw [same, patch_bad]
  exact bound

/-- Keep an oracle unchanged outside a set of addresses and refresh it
    on the set. A round may read the other domains to interpret its
    absorbed prefix and its registered commitment. -/
def refresh (domain : X → Prop) (f g : X → Y) : X → Y :=
  fun x => if domain x then g x else f x

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y] in
theorem outside (domain : X → Prop) (f g : X → Y) :
    ∀ x, ¬ domain x → refresh domain f g x = f x := fun _ hx => ite_eq_right hx

omit [DecidableEq Y] in
theorem resample (domain : X → Prop) (test : (X → Y) → ℝ≥0∞) :
    avg test = avg (fun f => avg fun g => test (refresh domain f g)) := by
  let sh : (X → Y) × (X → Y) → (X → Y) × (X → Y) :=
    fun a => (refresh domain a.1 a.2,refresh domain a.2 a.1)
  have inv : Function.Involutive sh := by
    rintro ⟨f,g⟩
    apply Prod.ext <;> funext x <;> by_cases h : domain x <;> simp [sh,refresh,h]
  have h := avg_permute inv.toPerm (fun p => test p.1)
  change avg (fun f => avg fun g => test (refresh domain f g)) =
    avg (fun f => avg fun _ : X → Y => test f) at h
  simpa only [avg_const] using h.symm

/-- Finding with side information from all other domains of the *same*
    quantum random oracle. The exceptional set may vary with that information.
    No independence between the adversary's leaf and the oracle is required. -/
theorem conditioned {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (domain : X → Prop) (bad : (X → Y) → X → Y → Prop)
    (guess : (X → Y) → (Σ B, W B) → X)
    (inside : ∀ f l, domain (guess f l))
    (causal : ∀ f g, (∀ x, ¬ domain x → f x = g x) → guess f = guess g)
    (stable : ∀ f g, (∀ x, ¬ domain x → f x = g x) → bad f = bad g)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hbad : ∀ f x, rate (bad f) x ≤ ε) :
    success I adv ρ (fun f leaf => bad f (guess f leaf) (f (guess f leaf))) ≤
      ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  unfold success
  rw [resample domain]
  apply avg_le
  intro base
  let overlay := refresh domain base
  let rare := bad base
  let : Nonempty (Ref rare) := exists_ref rare (fun x => (hbad base x).trans_lt h1)
  let test := fun f : X → Y => (parallelOracleRuntime (overlay f)).evalDistMap I adv ρ
    (fun leaf => rare (guess base leaf) (f (guess base leaf))) {True}
  have norm (g : X → Y) :
      (fun leaf => bad (overlay g) (guess (overlay g) leaf)
        (overlay g (guess (overlay g) leaf))) =
      (fun leaf => rare (guess base leaf) (g (guess base leaf))) := by
    rw [causal (overlay g) base (outside domain base g),
      stable (overlay g) base (outside domain base g)]
    funext l
    simp only [overlay,refresh,inside,ite_true,rare]
  change avg (fun g => (parallelOracleRuntime (overlay g)).evalDistMap I adv ρ
    (fun l => bad (overlay g) (guess (overlay g) l) (overlay g (guess (overlay g) l))) {True}) ≤ _
  simp_rw [norm]
  change avg test ≤ _
  have eq := avg_permute (swap_twice rare).toPerm (fun p => test p.2)
  change avg (fun g : Ref rare => avg (fun f => test (patch rare g f))) =
    avg (fun _ : Ref rare => avg test) at eq
  rw [avg_const] at eq
  rw [← eq]
  apply avg_le
  intro g
  let hidden := fun f : X → Y => {z | rare z (f z)}
  have same (f : X → Y) (x : X) (no : x ∉ hidden f) :
      overlay (patch rare g f) x = overlay g.val x := by
    unfold overlay refresh patch
    simp only [ite_eq_right (show ¬ rare x (f x) from no)]
  have bound := Quantum.sum_mul_evalDistMap_mem_parallel_le_of_isPointBound I (overlay g.val)
    (fun f => overlay (patch rare g f)) (fun _ => 1 / (Fintype.card (X → Y) : ℝ))
    (by intros; positivity) hidden same ε h0
    (fun z => (projection rare z).le.trans (hbad base z)) hq hQ ρ (guess base)
  unfold avg test
  simp_rw [patch_bad]
  exact bound

theorem covered {k : ℕ} (win : (X → Y) → (Σ B, W B) → Prop)
    (hit : Fin k → (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f leaf, win f leaf → ∃ i, hit i f leaf) :
    success I adv ρ win ≤ ∑ i, success I adv ρ (hit i) := by
  unfold success avg
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_le_sum (fun f _ => ?_)
  rw [← Finset.mul_sum]
  apply mul_le_mul' le_rfl
  simp only [QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True)]
  rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  apply tsum_le_tsum
  intro leaf
  by_cases hw : win f leaf
  · obtain ⟨i, hi⟩ := cover f leaf hw
    refine le_trans ?_ (Finset.single_le_sum (f := fun j =>
      ENNReal.ofReal ((parallelOracleRuntime f).jointPost I adv ρ leaf).matrix.trace.re *
        Set.indicator {True} (1 : Prop → ℝ≥0∞) (hit j f leaf))
      (fun _ _ => bot_le) (Finset.mem_univ i))
    simp [hw, hi]
  · simp [hw]

/-- A verifier accepting a false claim can be charged to the first round
    where its local invariant fails. The bound uses the sum of the local
    rates, without an additional factor for the number of rounds. -/
theorem find_any {q Q k : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (bad : Fin k → X → Y → Prop) (guess : Fin k → (X → Y) → (Σ B, W B) → X)
    (causal : ∀ i f g, (∀ x, (∀ y, ¬ bad i x y) → f x = g x) → guess i f = guess i g)
    (win : (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f leaf, win f leaf → ∃ i, bad i (guess i f leaf) (f (guess i f leaf)))
    (ε : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i < 1)
    (hbad : ∀ i x, rate (bad i) x ≤ ε i) :
    success I adv ρ win ≤
      ENNReal.ofReal (∑ i, ε i) * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  let hit := fun (i : Fin k) (f : X → Y) (leaf : Σ B, W B) =>
    bad i (guess i f leaf) (f (guess i f leaf))
  have events := covered I adv ρ win hit cover
  refine events.trans ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => h0 i), Finset.sum_mul]
  exact Finset.sum_le_sum (fun i _ => find I adv ρ hq hQ (bad i) (guess i) (causal i) (h0 i) (h1 i) (hbad i))

end Quantum
end
end FormalProof4FHE.HasteBoots.HayateFiatShamir

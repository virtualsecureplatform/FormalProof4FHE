module
public import FormalProof4FHE.HasteBoots.LiftWhirAndGkr

@[expose] public section

/-! Round-state reduction following the state-function approach of ePrint 2025/1993.
The states are indexed by oracle observations, including repeated observations.
For each prefix the caller supplies a bound on the mass of its bad challenges.
These local obligations still require the concrete LiftWHIR transcript semantics. -/

namespace FormalProof4FHE.HasteBoots.WhirRoundState
open MeasureTheory InputIndexedOracle WhirZkAndMachine LiftWhirAndGkr WhirParameters

variable {Ω : Type} {Q : ℕ}

def flip (state : ℕ → Set Ω) (i : Fin Q) : Set Ω :=
  state (i.val + 1) \ state i.val

/-- Every accepting history that begins outside the good state crosses into
it at some observation. No monotonicity or independence assumption is needed. -/
theorem cover (state : ℕ → Set Ω) (forged collision : Set Ω)
    (start : ∀ x ∈ forged, x ∉ collision → x ∉ state 0)
    (finish : ∀ x ∈ forged, x ∉ collision → x ∈ state Q) :
    forged ⊆ collision ∪ ⋃ i : Fin Q, flip state i := by
  intro x hx
  by_cases hc : x ∈ collision
  · exact Or.inl hc
  right
  by_contra h
  have outside : ∀ n ≤ Q, x ∉ state n := by
    intro n
    induction n with
    | zero => exact fun _ => start x hx hc
    | succ n ih =>
      intro hn hin
      exact h (Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hin, ih (by omega)⟩)
  exact outside Q le_rfl (finish x hx hc)

/-- Sum the prefix-local estimates at a fixed observation. The mass budget
also permits stopped histories, whose total active mass can be below one. -/
theorem local_bound [MeasurableSpace Ω] (μ : Measure Ω) {H : Type} [Fintype H]
    (event : Set Ω) (history : H → Set Ω) (ε : ENNReal)
    (active : event ⊆ ⋃ h, history h)
    (mass : ∑ h, μ (history h) ≤ 1)
    (bad : ∀ h, μ (event ∩ history h) ≤ μ (history h) * ε) :
    μ event ≤ ε := by
  calc
    μ event ≤ μ (⋃ h, event ∩ history h) := by
      apply measure_mono
      intro x hx
      obtain ⟨h, hh⟩ := Set.mem_iUnion.mp (active hx)
      exact Set.mem_iUnion.mpr ⟨h, hx, hh⟩
    _ ≤ ∑ h, μ (event ∩ history h) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ h, μ (history h) * ε := Finset.sum_le_sum fun h _ => bad h
    _ ≤ ε := by rw [← Finset.sum_mul]; simpa using mul_le_mul_of_nonneg_right mass (show 0 ≤ ε from bot_le)

/-- For a fresh challenge, a finite set of bad answers gives the local
estimate used by `protocol13`. Repeated oracle inputs require a separate
argument unless the same conditional bound is available. -/
theorem count_bad_answers [MeasurableSpace Ω] (μ : Measure Ω) {A : Type} [Fintype A]
    (event history : Set Ω) (answer : Ω → A) (bad : Finset A) (ε : ENNReal)
    (support : ∀ x ∈ event ∩ history, answer x ∈ bad)
    (fresh : ∀ a ∈ bad, μ {x ∈ history | answer x = a} ≤ μ history / Fintype.card A)
    (rate : (bad.card : ENNReal) / Fintype.card A ≤ ε) :
    μ (event ∩ history) ≤ μ history * ε := by
  calc
    μ (event ∩ history) ≤ μ (⋃ a : ↥bad, {x ∈ history | answer x = a.val}) := by
      apply measure_mono
      intro x hx
      exact Set.mem_iUnion.mpr ⟨⟨answer x, support x hx⟩, hx.2, rfl⟩
    _ ≤ ∑ a : ↥bad, μ {x ∈ history | answer x = a.val} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _a : ↥bad, μ history / Fintype.card A :=
      Finset.sum_le_sum fun a _ => fresh a.val a.property
    _ = μ history * ((bad.card : ENNReal) / Fintype.card A) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        div_eq_mul_inv]
      ac_rfl
    _ ≤ μ history * ε := mul_le_mul_of_nonneg_left rate (show 0 ≤ μ history from bot_le)

noncomputable section

/-- Charge only previously unseen coordinates. A repeated read contributes
no fresh entropy. Each history may select a different set of coordinates. -/
theorem fresh_block {Tape : Type} [MeasurableSpace Tape] (coins : Measure Tape)
    [IsProbabilityMeasure coins] (tapes : Set Tape) (seen newBytes : Finset Coordinate)
    (values : World) (fresh : Disjoint seen newBytes) (a : ↥newBytes → Byte) :
    (coins.prod law) {x ∈ tapes ×ˢ assignment seen values |
      (fun c : ↥newBytes => x.2 c.val) = a} ≤
    (coins.prod law) (tapes ×ˢ assignment seen values) /
      Fintype.card (↥newBytes → Byte) := by
  classical
  let extend : World := fun c => if h : c ∈ newBytes then a ⟨c, h⟩ else values c
  calc
    _ ≤ (coins.prod law) (tapes ×ˢ assignment (seen ∪ newBytes) extend) := by
      apply measure_mono
      rintro ⟨t, w⟩ ⟨⟨ht, hw⟩, ha⟩
      refine ⟨ht, ?_⟩
      intro c hc
      change w c = extend c
      by_cases h : c ∈ newBytes
      · simpa [extend, h] using congrFun ha ⟨c, h⟩
      · simpa [extend, h] using hw c ((Finset.mem_union.mp hc).resolve_right h)
    _ = _ := by
      rw [Measure.prod_prod, Measure.prod_prod, assignment_mass, assignment_mass,
        Finset.card_union_of_disjoint fresh, pow_add, Fintype.card_fun, Fintype.card_coe]
      simp only [Byte, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv,
        ENNReal.inv_pow, mul_assoc]


/-- Prefixes with disjoint histories have total probability at most one. -/
theorem history_mass [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {H : Type} [Fintype H] (history : H → Set Ω)
    (disjoint : Pairwise (Function.onFun Disjoint history))
    (meas : ∀ h, MeasurableSet (history h)) :
    ∑ h, μ (history h) ≤ 1 := by
  have hu := measure_iUnion (μ := μ) disjoint meas
  rw [tsum_fintype] at hu
  rw [← hu, ← measure_univ (μ := μ)]
  exact measure_mono (Set.subset_univ _)

/-- A concrete prefix certificate for the local inequality. The bad set
is over assignments to distinct, as yet unobserved coordinates. -/
structure PrefixBound {Tape : Type} (event history : Set (Tape × World))
    (ε : ENNReal) where
  tapes : Set Tape
  seen : Finset Coordinate
  newBytes : Finset Coordinate
  values : World
  exactHistory : history = tapes ×ˢ assignment seen values
  fresh : Disjoint seen newBytes
  bad : Finset (↥newBytes → Byte)
  support : ∀ x ∈ event ∩ history, (fun c : ↥newBytes => x.2 c.val) ∈ bad
  rate : (bad.card : ENNReal) / Fintype.card (↥newBytes → Byte) ≤ ε

theorem PrefixBound.bound {Tape : Type} [MeasurableSpace Tape] (coins : Measure Tape)
    [IsProbabilityMeasure coins] {event history : Set (Tape × World)} {ε : ENNReal}
    (p : PrefixBound event history ε) :
    (coins.prod law) (event ∩ history) ≤ (coins.prod law) history * ε := by
  obtain ⟨tapes, seen, newBytes, values, rfl, fresh, bad, support, rate⟩ := p
  exact count_bad_answers _ _ _ (fun x c => x.2 c.val) bad _ support
    (fun a _ => fresh_block coins tapes seen newBytes values fresh a) rate

theorem protocol13 {Tape H : Type} [MeasurableSpace Tape] [Fintype H]
    (coins : Measure Tape) [IsProbabilityMeasure coins] (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input) (hm : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World)) (state : ℕ → Set (Tape × World))
    (history : Fin Q → H → Set (Tape × World))
    (start : ∀ x ∈ forged, x ∉ TapeSha512Collision inputs → x ∉ state 0)
    (finish : ∀ x ∈ forged, x ∉ TapeSha512Collision inputs → x ∈ state Q)
    (active : ∀ i : Fin Q, flip state i ⊆ ⋃ h, history i h)
    (disjoint : ∀ i, Pairwise (Function.onFun Disjoint (history i)))
    (meas : ∀ i h, MeasurableSet (history i h))
    (cert : ∀ i h, PrefixBound (flip state i) (history i h)
      (ENNReal.ofReal (round7Protocol13ClassicalTotalRbrError goldExt4Size : ℝ))) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  round7Protocol13_machine_rom_128 coins hQ inputs hm forged (flip state)
    (cover state forged _ start finish)
    (fun i => local_bound _ _ _ _ (active i)
      (history_mass _ _ (disjoint i) (meas i)) (fun h => (cert i h).bound coins))

theorem protocol14 {Tape H : Type} [MeasurableSpace Tape] [Fintype H]
    (coins : Measure Tape) [IsProbabilityMeasure coins] (hQ : Q ≤ 2 ^ 128)
    (inputs : Tape → Fin Q → Input) (hm : MeasurableSet (TapeSha512Collision inputs))
    (forged : Set (Tape × World)) (state : ℕ → Set (Tape × World))
    (history : Fin Q → H → Set (Tape × World))
    (start : ∀ x ∈ forged, x ∉ TapeSha512Collision inputs → x ∉ state 0)
    (finish : ∀ x ∈ forged, x ∉ TapeSha512Collision inputs → x ∈ state Q)
    (active : ∀ i : Fin Q, flip state i ⊆ ⋃ h, history i h)
    (disjoint : ∀ i, Pairwise (Function.onFun Disjoint (history i)))
    (meas : ∀ i h, MeasurableSet (history i h))
    (cert : ∀ i h, PrefixBound (flip state i) (history i h)
      (ENNReal.ofReal (round7Protocol14HvzkClassicalTotalRbrError goldExt4Size : ℝ))) :
    (2 : ENNReal) ^ 128 * (coins.prod law) forged ≤ (Q : ENNReal) :=
  round7Protocol14_hvzk_machine_rom_128 coins hQ inputs hm forged (flip state)
    (cover state forged _ start finish)
    (fun i => local_bound _ _ _ _ (active i)
      (history_mass _ _ (disjoint i) (meas i)) (fun h => (cert i h).bound coins))

end
end FormalProof4FHE.HasteBoots.WhirRoundState

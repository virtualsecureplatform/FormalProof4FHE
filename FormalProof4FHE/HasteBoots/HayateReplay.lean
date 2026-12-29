module
public import FormalProof4FHE.HasteBoots.HayateFiatShamir
public import FormalProof4FHE.HasteBoots.Protocol17PrefixAndVfheSecurity

@[expose] public section
/-!
# Causal quantum Fiat–Shamir replay with domain-separated rounds

A leaf contains the submitted proof. The verifier queries the actual oracle
to reconstruct the challenges in order. The replay state may also carry
analysis-only information such as the fixed source bank. A decoder for the
current challenge input must identify its local test. No other information
about the state is required to be recoverable.

The verified bound concerns the event where this identification succeeds.
A separate lemma charges unsuccessful binding on the same probability space.
-/
namespace FormalProof4FHE.HasteBoots.HayateReplay

open Quantum MeasureTheory HayateFiatShamir
open scoped Classical ENNReal
noncomputable section

structure Machine (X Y S : Type) (k : ℕ) where
  input : Fin k → S → X
  step : Fin k → S → Y → S

namespace Machine
variable {X Y S M : Type} {k : ℕ} (m : Machine X Y S k)

/-- Reconstruct the prefix from the oracle, including when a noninteractive
    proof omits all the challenge values. -/
def run (f : Fin k × X → Y) (start : S) : ℕ → S
  | 0 => start
  | n+1 =>
    let s := run f start n
    if h : n < k then m.step ⟨n,h⟩ s (f (⟨n,h⟩, m.input ⟨n,h⟩ s)) else s

theorem run_step (f : Fin k × X → Y) (start : S) (i : Fin k) :
    m.run f start (i.val+1) =
      m.step i (m.run f start i.val) (f (i, m.input i (m.run f start i.val))) := by
  rw [run]
  simp only [i.isLt, ↓reduceDIte]

theorem causal (f g : Fin k × X → Y) (start : S) (n : ℕ)
    (same : ∀ i : Fin k, i.val < n → ∀ x, f (i,x) = g (i,x)) :
    m.run f start n = m.run g start n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run, run, ih (fun i hi => same i (by omega))]
    split
    · rename_i hn
      rw [same ⟨n,hn⟩ (Nat.lt_succ_self n)]
    · rfl

def linked (mark : Fin k → S → M) (decode : Fin k → X → M)
    (f : Fin k × X → Y) (start : S) : Prop :=
  ∀ i, let s := m.run f start i.val
       decode i (m.input i s) = mark i s

theorem first_loss (active : ℕ → S → Prop) (mark : Fin k → S → M)
    (decode : Fin k → X → M) (loss : Fin k → M → Y → Prop)
    (stepLoss : ∀ i : Fin k, ∀ s y, active i.val s →
      ¬ active (i.val+1) (m.step i s y) → loss i (mark i s) y)
    (f : Fin k × X → Y) (start : S) (ha : active 0 start)
    (hb : ¬ active k (m.run f start k)) (hl : m.linked mark decode f start) :
    ∃ i : Fin k, let a := m.input i (m.run f start i.val)
                 loss i (decode i a) (f (i,a)) := by
  by_contra none
  apply hb
  suffices ∀ n, n ≤ k → active n (m.run f start n) from this k le_rfl
  intro n h
  induction n with
  | zero => exact ha
  | succ n ih =>
    let i : Fin k := ⟨n,h⟩
    by_contra next
    rw [show n+1 = i.val + 1 from rfl, m.run_step] at next
    apply none
    refine ⟨i, ?_⟩
    dsimp only
    rw [hl i]
    exact stepLoss i _ _ (ih (by omega)) next

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec (Fin k × X) Y) W A) (ρ : SubState A)

omit [Fintype X] [DecidableEq X] in
/-- Replay in one domain of a larger oracle. The initial state can include
    results of any other verifier phases in disjoint domains. -/
theorem hitsIn {D : Type} [Fintype D] [DecidableEq D]
    (P : QuantumComp L (qromBatchSpec D Y) W A)
    (embed : Fin k × X → D) (inj : Function.Injective embed)
    {q Q : ℕ} (hq : P.IsTotalQueryBound q) (hQ : P.IsPointBound Q)
    (init : (D → Y) → (Σ B, W B) → S)
    (stable : ∀ f g, (∀ z, z ∉ Set.range embed → f z = g z) → init f = init g)
    (test : Fin k → X → Y → Prop)
    (ε : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i < 1)
    (localRate : ∀ i x, rate (test i) x ≤ ε i)
    (win : (D → Y) → (Σ B, W B) → Prop)
    (hw : ∀ f leaf, win f leaf → ∃ i : Fin k,
      let x := m.input i (m.run (f ∘ embed) (init f leaf) i.val)
      test i x (f (embed (i,x)))) :
    success I P ρ win ≤ ENNReal.ofReal (∑ i, ε i) *
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  let bad := fun (i : Fin k) (z : D) y => ∃ x, z = embed (i,x) ∧ test i x y
  let guess := fun (i : Fin k) (f : D → Y) leaf =>
    embed (i, m.input i (m.run (f ∘ embed) (init f leaf) i.val))
  refine find_any I P ρ hq hQ bad guess ?_ win ?_ ε h0 h1 ?_
  · intro i f g agree
    have e := stable f g (fun z hz => agree z (by
      rintro y ⟨x, h, _⟩
      exact hz ⟨(i,x), h.symm⟩))
    funext leaf
    have eq := m.causal (f ∘ embed) (g ∘ embed) (init g leaf) i.val (by
      intro j hj x
      apply agree
      rintro y ⟨u, h, _⟩
      exact (ne_of_lt hj) (congrArg (fun p => p.1.val) (inj h)))
    simp only [guess, e, eq]
  · intro f leaf h
    obtain ⟨i, hi⟩ := hw f leaf h
    exact ⟨i, _, rfl, hi⟩
  · intro i z
    by_cases hz : ∃ x, z = embed (i,x)
    · obtain ⟨x, rfl⟩ := hz
      have eq : bad i (embed (i,x)) = test i x := by
        funext y
        apply propext
        constructor
        · intro h
          obtain ⟨u, hu, hl⟩ := h
          have eqx : x = u := congrArg Prod.snd (inj hu)
          exact eqx.symm ▸ hl
        · intro h
          exact ⟨x, rfl, h⟩
      unfold rate
      rw [eq]
      exact localRate i x
    · have eq : bad i z = fun _ => False := by
        funext y
        apply propext
        constructor
        · intro h
          obtain ⟨x,hx,_⟩ := h
          exact hz ⟨x,hx⟩
        · exact False.elim
      simpa [rate, eq] using h0 i

omit [Fintype X] [DecidableEq X] in
/-- Apply the replay bound to the first loss of a state predicate. -/
theorem quantumIn {D : Type} [Fintype D] [DecidableEq D]
    (P : QuantumComp L (qromBatchSpec D Y) W A)
    (embed : Fin k × X → D) (inj : Function.Injective embed)
    {q Q : ℕ} (hq : P.IsTotalQueryBound q) (hQ : P.IsPointBound Q)
    (init : (D → Y) → (Σ B, W B) → S)
    (stable : ∀ f g, (∀ z, z ∉ Set.range embed → f z = g z) → init f = init g)
    (active : ℕ → S → Prop) (mark : Fin k → S → M)
    (decode : Fin k → X → M) (loss : Fin k → M → Y → Prop)
    (stepLoss : ∀ i : Fin k, ∀ s y, active i.val s →
      ¬ active (i.val+1) (m.step i s y) → loss i (mark i s) y)
    (ε : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i < 1)
    (localRate : ∀ i a, rate (loss i) a ≤ ε i)
    (win : (D → Y) → (Σ B, W B) → Prop)
    (hw : ∀ f leaf, win f leaf →
      active 0 (init f leaf) ∧ ¬ active k (m.run (f ∘ embed) (init f leaf) k) ∧
      m.linked mark decode (f ∘ embed) (init f leaf)) :
    success I P ρ win ≤ ENNReal.ofReal (∑ i, ε i) *
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  refine m.hitsIn I ρ P embed inj hq hQ init stable (fun i x => loss i (decode i x))
    ε h0 h1 (fun i x => localRate i (decode i x)) win ?_
  intro f leaf h
  obtain ⟨start, finish, auth⟩ := hw f leaf h
  exact m.first_loss active mark decode loss stepLoss (f ∘ embed)
    (init f leaf) start finish auth

theorem quantum {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (init : (Σ B, W B) → S)
    (active : ℕ → S → Prop) (mark : Fin k → S → M)
    (decode : Fin k → X → M) (loss : Fin k → M → Y → Prop)
    (stepLoss : ∀ i : Fin k, ∀ s y, active i.val s →
      ¬ active (i.val+1) (m.step i s y) → loss i (mark i s) y)
    (ε : Fin k → ℝ) (h0 : ∀ i, 0 ≤ ε i) (h1 : ∀ i, ε i < 1)
    (localRate : ∀ i a, rate (loss i) a ≤ ε i)
    (win : (Fin k × X → Y) → (Σ B, W B) → Prop)
    (hw : ∀ f leaf, win f leaf →
      active 0 (init leaf) ∧ ¬ active k (m.run f (init leaf) k) ∧
      m.linked mark decode f (init leaf)) :
    success I adv ρ win ≤ ENNReal.ofReal (∑ i, ε i) *
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  exact m.quantumIn I ρ adv id Function.injective_id hq hQ (fun _ => init)
    (fun _ _ _ => rfl) active mark decode loss stepLoss ε h0 h1 localRate win hw

end Machine

section
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)

theorem split_success (win left right : (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f leaf, win f leaf → left f leaf ∨ right f leaf) :
    success I adv ρ win ≤ success I adv ρ left + success I adv ρ right := by
  let events : Fin 2 → (X → Y) → (Σ B, W B) → Prop := ![left, right]
  have h : ∀ f leaf, win f leaf → ∃ i, events i f leaf := by
    intro f leaf hw
    rcases cover f leaf hw with hl | hr
    · exact ⟨0,hl⟩
    · exact ⟨1,hr⟩
  simpa [Fin.sum_univ_succ, events] using covered I adv ρ win events h

theorem success_mono (win event : (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f leaf, win f leaf → event f leaf) :
    success I adv ρ win ≤ success I adv ρ event := by
  simpa using covered I adv ρ win (fun _ : Fin 1 => event)
    (fun f leaf hw => ⟨0, cover f leaf hw⟩)

end

theorem amplification {q Q : ℕ} (hq : q ≤ 2^64) (hQ : Q ≤ 2^64) :
    (1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2 ≤ (2:ℝ)^131 := by
  have hx : Real.sqrt ((q : ℝ) * Q) ≤ (2:ℝ)^64 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [sq]
    exact mul_le_mul (by exact_mod_cast hq) (by exact_mod_cast hQ) (by positivity) (by positivity)
  have hb : (1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2 ≤ (1 + 2 * (2:ℝ)^64)^2 := by gcongr
  exact hb.trans (by norm_num)

/-- Reserve 131 bits for the quantum finding factor, including its additive constant. -/
theorem scaled {q Q : ℕ} (hq : q ≤ 2^64) (hQ : Q ≤ 2^64)
    (bits : ℕ) {ε : ℝ} (he : ε ≤ 1 / (2 : ℝ)^(bits+131)) :
    ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) ≤
      ENNReal.ofReal (1 / (2 : ℝ)^bits) := by
  refine (mul_le_mul' (ENNReal.ofReal_le_ofReal he)
    (ENNReal.ofReal_le_ofReal (amplification hq hQ))).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), pow_add]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  field_simp

/-- At the advertised query horizon, the finding term by itself costs
    at most 2⁻¹³⁴. The rest of the 128-bit budget remains available for
    commitment and other errors. -/
theorem finding_cost {q Q : ℕ} (hq : q ≤ 2^64) (hQ : Q ≤ 2^64)
    {ε : ℝ} (he : ε ≤ 1 / (2^266 : ℝ)) :
    ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) ≤
      ENNReal.ofReal (1 / (2^134 : ℝ)) := by
  refine scaled hq hQ 134 (he.trans ?_)
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))

end
end FormalProof4FHE.HasteBoots.HayateReplay

module
public import FormalProof4FHE.HasteBoots.HayateQuantumBatchFold

@[expose] public section
/-!
# Sequential row batching in a quantum random oracle

The plain verifier makes one power challenge. The lifted verifier draws
two DEEP points, one independent coefficient per physical row and then
two more field elements for mixing the DEEP claims. Every draw has its own
domain. A submitted proof fixes the two DEEP reply vectors. The verifier
reconstructs the challenge points, row coefficients and mixing scalars.

The lifted invariant keeps a nonzero residual if either the partial sum
is nonzero or an as yet unprocessed row has a nonzero discrepancy. Losing
the invariant forces one affine equation in the current scalar challenge.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuantumOpening

open HayateOpening HayateReplay HayateFiatShamir
open WhirSharedSumcheck (dot)
open WhirAuxLinear (combine)
open WhirBatchFold (Bank)
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section

inductive Mode
  | plain
  | lifted
  deriving DecidableEq

def Mode.rounds (mode : Mode) (r : ℕ) : ℕ := match mode with
  | .plain => 1
  | .lifted => r+4

def Mode.degree (mode : Mode) (r : ℕ) : ℕ := match mode with
  | .plain => r
  | .lifted => 1

structure Opening (E : Type) (r : ℕ) where
  rows : Bank E r
  xs : List E
  opened : Fin r → E
  reply : (Fin r → E) × (Fin r → E)
  z : E × E
  v : Fin r → E
  g : E × E

variable {E X : Type} [Field E] {d s m r q w : ℕ}

namespace Opening
variable (a : Opening E r)

def residual : Fin r → E := a.opened - evals a.rows a.xs

def partialSum : E := ∑ i, a.v i * a.residual i

def alive (j : ℕ) : Prop :=
  a.partialSum ≠ 0 ∨ ∃ i : Fin r, j ≤ i.val ∧ a.residual i ≠ 0

def first : E := deepResidual a.rows a.xs.length a.z.1 a.reply.1 a.v

def second : E := deepResidual a.rows a.xs.length a.z.2 a.reply.2 a.v

def deep : Deep E r := ⟨fun _ => a.reply.1, fun _ _ => a.reply.2⟩

def partialDeep : E := a.partialSum + a.g.1 * a.first

def valid (mode : Mode) : Prop := match mode with
  | .plain => combine a.opened a.g.1 =
      dot (2^a.xs.length) (linear (fun i => a.g.1 ^ i.val) a.rows) (weights a.xs)
  | .lifted => liftClaim a.opened a.deep a.z a.v a.g =
      dot (2^a.xs.length) (linear a.v a.rows) (liftWeight a.xs a.z a.g)

theorem valid_plain : a.valid .plain ↔ combine a.residual a.g.1 = 0 := by
  simp only [valid, residual, ← plain_difference, sub_eq_zero]

theorem valid_lifted : a.valid .lifted ↔ a.partialDeep + a.g.2 * a.second = 0 := by
  simp only [valid]
  rw [← sub_eq_zero, lift_difference]
  rfl

def addRow (j : Fin r) (y : E) : Opening E r :=
  { a with v := fun i => a.v i + if i = j then y else 0 }

theorem partial_add (j : Fin r) (y : E) :
    (a.addRow j y).partialSum = a.partialSum + y * a.residual j := by
  simp [partialSum, addRow, residual, add_mul, Finset.sum_add_distrib, ite_mul]

theorem lose_row (j : Fin r) (y : E)
    (ha : a.alive j.val) (hb : ¬ (a.addRow j y).alive (j.val+1)) :
    a.residual j ≠ 0 ∧ a.partialSum + y * a.residual j = 0 := by
  unfold alive at hb
  rw [a.partial_add] at hb
  have he := not_not.mp (not_or.mp hb).1
  refine ⟨?_,he⟩
  intro hz
  rcases ha with hn | ⟨i,hi,hn⟩
  · exact hn (by simpa [hz] using he)
  · by_cases same : j = i
    · exact hn (same ▸ hz)
    · exact (not_or.mp hb).2 ⟨i, by omega, hn⟩

theorem alive_last : a.alive r ↔ a.partialSum ≠ 0 := by
  simp [alive, Nat.not_le_of_lt]

end Opening

def active (mode : Mode) (n : ℕ) (a : Opening E r) : Prop := match mode with
  | .plain => if n = 0 then ∃ j, a.residual j ≠ 0 else ¬a.valid .plain
  | .lifted =>
    if n ≤ r+2 then a.alive (n-2)
    else if n = r+3 then a.partialDeep ≠ 0
    else ¬a.valid .lifted

abbrev Local (E : Type) (r : ℕ) := (Fin r → E) ⊕ (E × E)

def mark (mode : Mode) (i : Fin (mode.rounds r)) (a : Opening E r) : Local E r :=
  match mode with
  | .plain => .inl a.residual
  | .lifted =>
    if h0 : i.val < 2 then .inr 0
    else if h : i.val < r+2 then .inr (a.partialSum, a.residual ⟨i.val-2, by omega⟩)
    else if i.val = r+2 then .inr (a.partialSum, a.first)
    else .inr (a.partialDeep, a.second)

def loss (mode : Mode) : Local E r → E → Prop
  | .inl e => fun y => mode = .plain ∧ (∃ j, e j ≠ 0) ∧ combine e y = 0
  | .inr p => fun y => mode = .lifted ∧ p.2 ≠ 0 ∧ p.1 + y * p.2 = 0

def step (mode : Mode) (i : Fin (mode.rounds r)) (a : Opening E r) (y : E) : Opening E r :=
  match mode with
  | .plain => { a with g := (y, 0) }
  | .lifted =>
    if h0 : i.val < 2 then { a with z := if i.val = 0 then (y, 0) else (a.z.1, y) }
    else if h : i.val < r+2 then a.addRow ⟨i.val-2, by omega⟩ y
    else if i.val = r+2 then { a with g := (y, 0) }
    else { a with g := (a.g.1, y) }


private theorem nonzero_slope {a b y : E} (ha : a ≠ 0) (h : a + y * b = 0) :
    b ≠ 0 := by
  rintro rfl
  exact ha (by simpa using h)

theorem step_loss (mode : Mode) (i : Fin (mode.rounds r)) (a : Opening E r) (y : E)
    (ha : active mode i.val a) (hb : ¬active mode (i.val+1) (step mode i a y)) :
    loss mode (mark mode i a) y := by
  cases mode with
  | plain =>
    have hi : i.val = 0 := by have h : i.val < 1 := i.isLt; omega
    simp only [active, hi, ↓reduceIte, Nat.succ_ne_zero, not_not] at ha hb
    exact ⟨rfl, ha, (Opening.valid_plain _).mp hb⟩
  | lifted =>
    have hi : i.val < r+4 := i.isLt
    by_cases h0 : i.val < 2
    · have h1 : i.val ≤ r+2 := by omega
      have h2 : i.val+1 ≤ r+2 := by omega
      have he : i.val+1-2 = i.val-2 := by omega
      simp only [active, h1, h2, ↓reduceIte, step, h0, he, ↓reduceDIte] at ha hb
      exact False.elim (hb ha)
    by_cases h1 : i.val < r+2
    · have h2 : i.val+1 ≤ r+2 := h1
      have he : i.val+1-2 = i.val-2+1 := by omega
      simp only [active, h1.le, h2, ↓reduceIte, step, h0, h1, he, ↓reduceDIte] at ha hb
      simp only [mark, h0, h1, ↓reduceDIte, loss, true_and]
      exact a.lose_row ⟨i.val-2, by omega⟩ y ha hb
    by_cases h2 : i.val = r+2
    · simp only [active, h2, le_refl, ↓reduceIte, Nat.add_sub_cancel, Opening.alive_last] at ha
      have h3 : ¬ i.val+1 ≤ r+2 := by omega
      have h4 : i.val+1 = r+3 := by omega
      simp only [active, ite_eq_right h3, ite_eq_left h4, step, dite_eq_right h0, dite_eq_right h1, ite_eq_left h2, ne_eq, not_not]
        at hb
      have he : a.partialSum + y * a.first = 0 := hb
      simp only [mark, dite_eq_right h0, dite_eq_right h1, ite_eq_left h2, loss, true_and]
      exact ⟨nonzero_slope ha he, he⟩
    · have h3 : ¬ i.val ≤ r+2 := by omega
      have h4 : i.val = r+3 := by omega
      have h5 : ¬ i.val+1 ≤ r+2 := by omega
      have h6 : i.val+1 ≠ r+3 := by omega
      simp only [active, ite_eq_right h3, ite_eq_left h4] at ha
      simp only [active, h5, h6, ↓reduceIte, not_not] at hb
      rw [Opening.valid_lifted] at hb
      simp only [step, h0, h1, h2, ↓reduceIte, ↓reduceDIte] at hb
      have he : a.partialDeep + y * a.second = 0 := hb
      simp only [mark, h0, h1, h2, ↓reduceIte, ↓reduceDIte, loss, true_and]
      exact ⟨nonzero_slope ha he, he⟩


theorem loss_rate [Fintype E] (mode : Mode) (a : Local E r) :
    rate (loss mode) a ≤ (mode.degree r : ℝ) / Fintype.card E := by
  cases a with
  | inl e =>
    by_cases h : mode = .plain ∧ ∃ j, e j ≠ 0
    · have hroot := Protocol16VirtualAndQromSecurity.batchFold_power_transition e h.2
      have hcast := (Rat.cast_le (K := ℝ)).mpr hroot
      simpa only [rate, loss, h.1, h.2, true_and, combine, mul_comm, Mode.degree,
        Rat.cast_div, Rat.cast_natCast] using! hcast
    · simp only [rate, loss, ← and_assoc, h, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | inr p =>
    by_cases h : mode = .lifted ∧ p.2 ≠ 0
    · have hc : (Finset.univ.filter (fun y : E => p.1 + y * p.2 = 0)).card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        exact mul_right_cancel₀ h.2 (add_left_cancel
          (((Finset.mem_filter.mp hx).2).trans ((Finset.mem_filter.mp hy).2).symm))
      simp only [rate, loss, h.1, ne_eq, h.2, not_false_eq_true, true_and, Mode.degree]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)
    · simp only [rate, loss, ← and_assoc, h, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity

def start (a : HayateQuantumBatchFold.State E d s m r q w)
    (reply : (Fin r → E) × (Fin r → E)) : Opening E r :=
  ⟨a.rows, a.xs, a.opened, reply, 0, 0, 0⟩

theorem initial (mode : Mode) (a : HayateQuantumBatchFold.State E d s m r q w)
    (reply : (Fin r → E) × (Fin r → E)) (h : ¬a.correct) :
    active mode 0 (start a reply) := by
  have bad : ∃ j, (start a reply).residual j ≠ 0 := by
    by_contra! hx
    apply h
    funext j
    exact sub_eq_zero.mp (hx j)
  cases mode with
  | plain => exact bad
  | lifted =>
    obtain ⟨j,hj⟩ := bad
    simp only [active, Nat.zero_le, ↓reduceIte]
    exact Or.inr ⟨j,Nat.zero_le _,hj⟩

theorem finish (mode : Mode) (a : Opening E r) (h : a.valid mode) :
    ¬ active mode (mode.rounds r) a := by
  cases mode <;> simp [Mode.rounds, active, h]


def verifier (mode : Mode) (encode : Fin (mode.rounds r) → Opening E r → X) :
    Machine X E (Opening E r) (mode.rounds r) :=
  ⟨encode, step mode⟩

theorem fixed_data (mode : Mode) (encode : Fin (mode.rounds r) → Opening E r → X)
    (f : Fin (mode.rounds r) × X → E) (a : Opening E r) (n : ℕ) :
    let b := (verifier mode encode).run f a n
    b.rows = a.rows ∧ b.xs = a.xs ∧ b.opened = a.opened ∧ b.reply = a.reply := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    dsimp only
    rw [Machine.run]
    split
    · simp only [verifier] at *
      cases mode
      · exact ih
      · simp only [step]
        split
        · exact ih
        · split
          · exact ih
          · split <;> exact ih
    · exact ih

variable {D : Type} [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D E) W A) (ρ : SubState A)

def tailCost (mode : Mode) (r N t Q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((mode.rounds r * mode.degree r : ℕ) : ℝ) / N) *
    ENNReal.ofReal ((1 + 2 * Real.sqrt ((t : ℝ) * Q)) ^ 2)

theorem linked_bound_in (mode : Mode) (encode : Fin (mode.rounds r) → Opening E r → X)
    (decode : Fin (mode.rounds r) → X → Local E r)
    (embed : Fin (mode.rounds r) × X → D) (inj : Function.Injective embed)
    (init : (D → E) → (Σ B, W B) → Opening E r)
    (stable : ∀ f g, (∀ z, z ∉ Set.range embed → f z = g z) → init f = init g)
    {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : mode.degree r < Fintype.card E) :
    success I adv ρ (fun f b =>
      let v := verifier mode encode
      active mode 0 (init f b) ∧
        (v.run (f ∘ embed) (init f b) (mode.rounds r)).valid mode ∧
        v.linked (mark mode) decode (f ∘ embed) (init f b)) ≤
      tailCost mode r (Fintype.card E) t Q := by
  let ε := fun _ : Fin (mode.rounds r) => (mode.degree r : ℝ) / Fintype.card E
  have e1 : ∀ i, ε i < 1 := by
    intro i
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast small)
  have es : ∑ i, ε i = ((mode.rounds r * mode.degree r : ℕ) : ℝ) / Fintype.card E := by
    simp [ε, nsmul_eq_mul, mul_div_assoc]
  unfold tailCost
  rw [← es]
  apply (verifier mode encode).quantumIn I ρ adv embed inj ht hQ init stable
    (active mode) (mark mode) decode (fun _ => loss mode) (step_loss mode) ε
    (by intro i; unfold ε; positivity) e1 (fun _ => loss_rate mode)
  intro f b h
  exact ⟨h.1, finish _ _ h.2.1, h.2.2⟩

end
end FormalProof4FHE.HasteBoots.HayateQuantumOpening

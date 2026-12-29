module
public import FormalProof4FHE.HasteBoots.HayateOpening
public import FormalProof4FHE.HasteBoots.HayateReplay
public import FormalProof4FHE.HasteBoots.HayateGoldSix

@[expose] public section
/-!
# Sparse BatchFold in a finite quantum random oracle

A submitted proof fixes every coefficient pair and the final row vector.
The verifier reconstructs γ, ρ and the d variable challenges from separate
round domains. The only hidden data in a replay are the rows against which
the submitted openings are evaluated.

The quantum theorem charges two explicit events on the same oracle space.
One is failure to bind the prefix before a draw to the indicated local
discrepancy. The other is acceptance of an incorrect terminal vector.
No interactive-to-noninteractive loss is assumed for the algebraic part.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuantumBatchFold

open HayateBatchFold HayateFiatShamir HayateReplay
open Protocol16VirtualAndQromSecurity
open WhirBatchFold (Bank bind poly total)
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section

variable {E X : Type} [Field E] {d s m r q w : ℕ}

/-- The proof has exactly one projective message for each variable.
    Accesses outside the transcript are padded by zero. -/
structure Packet (E : Type) (d s m r q w : ℕ) where
  req : Requests E s m r q w
  rows : Bank E r
  sent : Fin d → E × E
  opened : Fin r → E

structure State (E : Type) (d s m r q w : ℕ) extends Packet E d s m r q w where
  gamma : E
  rho : E
  xs : List E
  claim : E

def start (p : Packet E d s m r q w) : State E d s m r q w := ⟨p,0,0,[],0⟩

/-- Only the discrepancy at this round needs to be fixed by the prefix. -/
inductive Test (E : Type) (m q w : ℕ)
  | lanes (a : Fin m → Fin (q*w) → E)
  | rows (b : Fin m → E)
  | quadratic (δ : E) (c : E × E)
  deriving Fintype

def compress (a : Fin m → Fin (q*w) → E) (γ : E) (i : Fin m) : E :=
  ∑ j, a i j * γ ^ j.val

def loss (i : Fin (d+2)) : Test E m q w → E → Prop
  | .lanes a => fun y => i.val = 0 ∧ (∃ k j, a k j ≠ 0) ∧ ∀ k, compress a y k = 0
  | .rows b => fun y => i.val = 1 ∧ (∃ k, b k ≠ 0) ∧ (∑ k, b k * y ^ k.val) = 0
  | .quadratic δ c => fun y => 2 ≤ i.val ∧ δ ≠ 0 ∧ batchFoldNext δ c y = 0

def degree (m q w : ℕ) (i : Fin (d+2)) : ℕ :=
  if i.val = 0 then q*w else if i.val = 1 then m else 2

section Rates
variable [Fintype E]

private theorem cast_rate {n a N : ℕ} (h : (n : ℚ) / N ≤ (a : ℚ) / N) :
    (n : ℝ) / N ≤ (a : ℝ) / N := by
  simpa only [Rat.cast_div, Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr h

theorem loss_rate (i : Fin (d+2)) (t : Test E m q w) :
    rate (loss i) t ≤ (degree m q w i : ℝ) / Fintype.card E := by
  cases t with
  | lanes a =>
    by_cases h : i.val = 0 ∧ ∃ k j, a k j ≠ 0
    · have hγ := (batchFold_two_challenges (q := q) (width := w) a h.2).1
      unfold WhirSoundness.epsBatch at hγ
      simpa only [rate, loss, h.1, h.2, true_and, degree, compress, ↓reduceIte] using!
        cast_rate hγ
    · simp only [rate, loss, ← and_assoc, h, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | rows b =>
    by_cases h : i.val = 1 ∧ ∃ k, b k ≠ 0
    · simpa only [rate, loss, h.1, h.2, true_and, degree, Nat.one_ne_zero, ↓reduceIte] using!
        cast_rate (batchFold_power_transition b h.2)
    · simp only [rate, loss, ← and_assoc, h, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity
  | quadratic δ c =>
    by_cases h : 2 ≤ i.val ∧ δ ≠ 0
    · have h0 : i.val ≠ 0 := by omega
      have h1 : i.val ≠ 1 := by omega
      simp only [rate, loss, h.1, ne_eq, h.2, not_false_eq_true, true_and, degree, h0, h1, ↓reduceIte]
      apply cast_rate
      simpa [batchFoldNext] using! batchFold_projective_transition δ c.1 c.2 0
        (by simp) (by simpa using h.2)
    · simp only [rate, loss, ← and_assoc, h, false_and, Finset.filter_false,
        Finset.card_empty, Nat.cast_zero, zero_div]
      positivity

end Rates

theorem sum_degrees (d m q w : ℕ) :
    ∑ i : Fin (d+2), degree m q w i = q*w + m + 2*d := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [degree]
  omega


def Packet.diff (p : Packet E d s m r q w) (k : Fin m) (j : Fin (q*w)) : E :=
  p.req.claims k j - p.req.values p.rows d k j

def Packet.falseClaim (p : Packet E d s m r q w) : Prop := ∃ k j, p.diff k j ≠ 0

namespace State
variable (a : State E d s m r q w)

def left := bind a.xs (a.req.mixed a.rows a.rho)
def right := bind a.xs (a.req.compressed a.gamma)
def discrepancy (n : ℕ) : E := a.claim - total (2 ^ (d+2-n)) a.left a.right

def coeff (i : Fin (d+2)) : E × E :=
  if h : 2 ≤ i.val then a.sent ⟨i.val-2, by omega⟩ else 0

def check : Prop := a.claim = a.req.terminal a.gamma a.rho a.xs a.opened

def correct : Prop := a.opened = fun j => bind a.xs a.rows j 0

end State

def step (i : Fin (d+2)) (a : State E d s m r q w) (y : E) : State E d s m r q w :=
  if i.val = 0 then {a with gamma := y}
  else if i.val = 1 then {a with rho := y, xs := [], claim := a.req.target a.gamma y}
  else {a with xs := a.xs ++ [y], claim := batchFoldNext a.claim (a.coeff i) y}

def mark (i : Fin (d+2)) (a : State E d s m r q w) : Test E m q w :=
  if i.val = 0 then .lanes a.diff
  else if i.val = 1 then .rows (compress a.diff a.gamma)
  else
    let p := poly (2 ^ (d+2-(i.val+1))) a.left a.right
    .quadratic (a.discrepancy i.val) (a.coeff i - (p 0, p 2))

def active (n : ℕ) (a : State E d s m r q w) : Prop :=
  if n = 0 then a.falseClaim
  else if n = 1 then ∃ k, compress a.diff a.gamma k ≠ 0
  else a.discrepancy n ≠ 0

theorem step_loss (i : Fin (d+2)) (a : State E d s m r q w) (y : E)
    (ha : active i.val a) (hb : ¬ active (i.val+1) (step i a y)) :
    loss i (mark i a) y := by
  by_cases h0 : i.val = 0
  · simp [active, h0, step, Packet.falseClaim] at ha hb
    exact (by simpa [mark, h0, loss] using And.intro ha hb)
  by_cases h1 : i.val = 1
  · simp [active, h1, step, State.discrepancy, State.left, State.right, WhirBatchFold.bind]
      at ha hb
    simp only [mark, h1, Nat.one_ne_zero, ↓reduceIte, loss, true_and]
    refine ⟨ha, ?_⟩
    have eq := a.req.initial_difference a.rows d a.gamma y
    rw [sub_eq_zero.mp hb] at eq
    exact add_right_cancel (eq.trans (zero_add _).symm)
  have hi : 2 ≤ i.val := by omega
  have h2 : i.val+1 ≠ 1 := by omega
  simp only [active, h0, h1, h2, Nat.succ_ne_zero, ↓reduceIte, ne_eq, not_not] at ha hb
  simp only [mark, h0, h1, ↓reduceIte, loss]
  refine ⟨hi, ha, ?_⟩
  have hw : d+2-i.val = d+2-(i.val+1)+1 := by omega
  unfold State.discrepancy
  rw [hw, batchFoldNext_sub, next_true]
  simpa only [State.discrepancy, step, h0, h1, ↓reduceIte, State.left, State.right, bind_snoc]
    using hb

theorem finish (a : State E d s m r q w) (hc : a.check) (ho : a.correct) :
    ¬ active (d+2) a := by
  unfold State.check at hc
  rw [show a.opened = _ from ho, a.req.terminal_true] at hc
  simp [active, State.discrepancy, hc, State.left, State.right]


variable (encode : Fin (d+2) → State E d s m r q w → X)

def verifier : Machine X E (State E d s m r q w) (d+2) := ⟨encode, step⟩

def result (f : Fin (d+2) × X → E) (p : Packet E d s m r q w) :=
  (verifier encode).run f (start p) (d+2)

theorem replay_shape (f : Fin (d+2) × X → E) (p : Packet E d s m r q w) (n : ℕ)
    (hn : n ≤ d+2) :
    let a := (verifier encode).run f (start p) n
    a.toPacket = p ∧ a.xs.length = n-2 := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have ⟨hp, hx⟩ := ih (by omega)
    dsimp only
    rw [(verifier encode).run_step f (start p) ⟨n,hn⟩]
    change (step _ _ _).toPacket = p ∧ (step _ _ _).xs.length = n+1-2
    simp only [step]
    split
    · exact ⟨hp, hx.trans (by omega)⟩
    · split
      · exact ⟨hp, by simp; omega⟩
      · exact ⟨hp, by simp only [List.length_append, List.length_singleton, hx]; omega⟩

theorem result_shape (f : Fin (d+2) × X → E) (p : Packet E d s m r q w) :
    (result encode f p).toPacket = p ∧ (result encode f p).xs.length = d := by
  simpa [result] using replay_shape encode f p (d+2) le_rfl

variable (decode : Fin (d+2) → X → Test E m q w)

def boundPrefix (f : Fin (d+2) × X → E) (p : Packet E d s m r q w) : Prop :=
  (verifier encode).linked mark decode f (start p)

theorem boundPrefix_of_decode (h : ∀ i a, decode i (encode i a) = mark i a)
    (f : Fin (d+2) × X → E) (p : Packet E d s m r q w) :
    boundPrefix encode decode f p :=
  fun i => h i _



section Quantum
variable [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec (Fin (d+2) × X) E) W A) (ρ : SubState A)
    (packet : (Σ B, W B) → Packet E d s m r q w)

def linkedFailure (f : Fin (d+2) × X → E) (leaf : Σ B, W B) : Prop :=
  let p := packet leaf
  let a := result encode f p
  p.falseClaim ∧ a.check ∧ a.correct ∧ boundPrefix encode decode f p

def algebraCost (d m q w N t Q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((q*w + m + 2*d : ℕ) : ℝ) / N) *
    ENNReal.ofReal ((1 + 2 * Real.sqrt ((t : ℝ) * Q)) ^ 2)

omit [Fintype X] [DecidableEq X] in
theorem linked_bound_in {D : Type} [Fintype D] [DecidableEq D]
    (P : QuantumComp L (qromBatchSpec D E) W A) (embed : Fin (d+2) × X → D)
    (inj : Function.Injective embed)
    {t Q : ℕ} (ht : P.IsTotalQueryBound t) (hQ : P.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E) :
    success I P ρ (fun f => linkedFailure encode decode packet (f ∘ embed)) ≤
      algebraCost d m q w (Fintype.card E) t Q := by
  let ε := fun i : Fin (d+2) => (degree m q w i : ℝ) / Fintype.card E
  have e1 : ∀ i, ε i < 1 := by
    intro i
    have h := Finset.single_le_sum (f := degree (d := d) m q w)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    rw [sum_degrees] at h
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (h.trans_lt small))
  have es : ∑ i, ε i = ((q*w + m + 2*d : ℕ) : ℝ) / Fintype.card E := by
    simp only [ε, ← Finset.sum_div, ← Nat.cast_sum, sum_degrees]
  unfold algebraCost
  rw [← es]
  apply (verifier encode).quantumIn I ρ P embed inj ht hQ (fun _ b => start (packet b))
    (fun _ _ _ => rfl)
    active mark decode loss step_loss ε (by intro i; unfold ε; positivity) e1 loss_rate
  intro f b h
  exact ⟨h.1, finish _ h.2.1 h.2.2.1, h.2.2.2⟩


theorem linked_bound {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E) :
    success I adv ρ (linkedFailure encode decode packet) ≤
      algebraCost d m q w (Fintype.card E) t Q := by
  exact linked_bound_in encode decode I ρ packet adv id Function.injective_id ht hQ small

variable (accept : (Fin (d+2) × X → E) → (Σ B, W B) → Prop)

/-- Keep both binding events under the actual distribution of accepted proofs. -/
theorem sound {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E)
    (checked : ∀ f b, accept f b → (result encode f (packet b)).check) :
    success I adv ρ (fun f b => accept f b ∧ (packet b).falseClaim) ≤
      algebraCost d m q w (Fintype.card E) t Q +
        (success I adv ρ (fun f b => accept f b ∧ ¬boundPrefix encode decode f (packet b)) +
         success I adv ρ (fun f b => accept f b ∧ ¬(result encode f (packet b)).correct)) := by
  refine le_trans (split_success I adv ρ _ (linkedFailure encode decode packet)
    (fun f b => accept f b ∧ (¬boundPrefix encode decode f (packet b) ∨
      ¬(result encode f (packet b)).correct)) ?_) ?_
  · intro f b h
    by_cases hl : boundPrefix encode decode f (packet b)
    · by_cases ho : (result encode f (packet b)).correct
      · exact Or.inl ⟨h.2, checked f b h.1, ho, hl⟩
      · exact Or.inr ⟨h.1, Or.inr ho⟩
    · exact Or.inr ⟨h.1, Or.inl hl⟩
  · refine add_le_add (linked_bound encode decode I adv ρ packet ht hQ small)
      (split_success I adv ρ _ _ _ ?_)
    intro f b h
    exact and_or_left.mp h

/-- When the prefix directly carries the local data, the first binding
    obligation disappears. -/
theorem sound_of_decode {t Q : ℕ} (ht : adv.IsTotalQueryBound t) (hQ : adv.IsPointBound Q)
    (small : q*w + m + 2*d < Fintype.card E)
    (decoded : ∀ i a, decode i (encode i a) = mark i a)
    (checked : ∀ f b, accept f b → (result encode f (packet b)).check) :
    success I adv ρ (fun f b => accept f b ∧ (packet b).falseClaim) ≤
      algebraCost d m q w (Fintype.card E) t Q +
        success I adv ρ (fun f b => accept f b ∧ ¬(result encode f (packet b)).correct) := by
  refine le_trans (split_success I adv ρ _ (linkedFailure encode decode packet) _ ?_)
    (add_le_add (linked_bound encode decode I adv ρ packet ht hQ small) le_rfl)
  intro f b h
  by_cases ho : (result encode f (packet b)).correct
  · exact Or.inl ⟨h.2, checked f b h.1, ho, boundPrefix_of_decode encode decode decoded _ _⟩
  · exact Or.inr ⟨h.1, ho⟩

end Quantum

theorem pq128_algebra {d m q w : ℕ} (hd : d ≤ 18) (hm : m ≤ 320 * 1024 + 96)
    (hq : q ≤ 2^64) (hw : w ≤ 8) :
    q*w + m + 2*d < Fintype.card HayateGoldSix.K ∧
    (((q*w + m + 2*d : ℕ) : ℝ) / Fintype.card HayateGoldSix.K) ≤
      1 / (2^266 : ℝ) := by
  have h := HayateGoldSix.size.1
  have hp := Nat.mul_le_mul hq hw
  have hl : (q*w + m + 2*d) * 2^266 ≤ Fintype.card HayateGoldSix.K := by omega
  refine ⟨by omega, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast hl

theorem pq128_cost {d m q w t Q : ℕ} (hd : d ≤ 18) (hm : m ≤ 320 * 1024 + 96)
    (hq : q ≤ 2^64) (hw : w ≤ 8) (ht : t ≤ 2^64) (hQ : Q ≤ 2^64) :
    algebraCost d m q w (Fintype.card HayateGoldSix.K) t Q ≤
      ENNReal.ofReal (1 / (2^134 : ℝ)) :=
  finding_cost ht hQ (pq128_algebra hd hm hq hw).2

end
end FormalProof4FHE.HasteBoots.HayateQuantumBatchFold

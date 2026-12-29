module
public import FormalProof4FHE.HasteBoots.HayateScript

@[expose] public section
/-!
# Executing an ordered verifier on the quantum oracle

Each query is addressed by its tag and a function of the submitted
object and prior bytes. It suffices that two prefixes giving the same
address specify the same local event. The verifier need not compute
the event or evaluate a candidate list. Replay constructs its own
log, irrespective of the responses or of the submitted object.
-/
namespace FormalProof4FHE.HasteBoots.HayateVerifier

open HayateProfiles (Tape)
open HayateChecks HayateCosts HayateReplay HayateScript
open HayateFiatShamir (success)
open Quantum Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

variable {P A D X : Type} {bs : List Bool} {W : QReg → Type}

def wide (bs : List Bool) := univ.filter (fun i : Fin bs.length => bs.get i = true)

theorem wide_count (bs : List Bool) : (wide bs).card = bs.count true := by
  unfold wide
  have eq {I : Type} [Fintype I] (p : I → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    rw [← sum_filter]
    simp
  rw [eq]
  induction bs with
  | nil => simp
  | cons b bs ih =>
    let f : Fin (bs.length+1) → ℕ := fun i => if (b::bs).get i then 1 else 0
    change (∑ i, f i) = _
    rw [Fin.sum_univ_succ]
    change (if b then 1 else 0) + (∑ i, if bs.get i then 1 else 0) = _
    rw [ih]
    cases b <;> simp [add_comm]

def Fits (bs : List Bool) := bs.length ≤ 2^32 ∧ bs.count true ≤ 32

/-- Prefix consistency is imposed before seeing the response at i. -/
structure Format (P A X : Type) (bs : List Bool) where
  program : P → Script A bs
  label : Fin bs.length → P → List Tape → X
  fixed : ∀ (i : Fin bs.length) (p q : P) (xs ys : List Tape), xs.length = i.val → ys.length = i.val →
    label i p xs = label i q ys → ((program p).current xs).bad = ((program q).current ys).bad

namespace Format
variable (v : Format P A X bs)

def possible (i : Fin bs.length) (x : X) :=
  ∃ a : P × List Tape, a.2.length = i.val ∧ v.label i a.1 a.2 = x

def decode (i : Fin bs.length) (x : X) : Test :=
  if h : v.possible i x then (v.program h.choose.1).current h.choose.2 else .skip

theorem decoded (i : Fin bs.length) (p : P) (xs : List Tape) (len : xs.length = i.val) :
    (v.decode i (v.label i p xs)).bad = ((v.program p).current xs).bad := by
  have h : v.possible i (v.label i p xs) := ⟨(p,xs),len,rfl⟩
  rw [decode,dite_eq_left h]
  exact v.fixed _ _ _ _ _ h.choose_spec.1 len h.choose_spec.2

theorem light_decode (i : Fin bs.length) (hi : i ∉ wide bs) (x : X) :
    light (v.decode i x).bad := by
  unfold decode
  split
  · next h =>
    apply Script.current_light
    rw [h.choose_spec.1,List.getElem?_eq_getElem i.isLt]
    simp only [wide,mem_filter,mem_univ,true_and] at hi
    exact congrArg some (Bool.eq_false_iff.mpr hi)
  · change HayateTape.fraction (fun _ : Tape => False) ≤ 1 / (2:ℝ)^294
    simp only [HayateTape.fraction,HayateFiatShamir.rate,Finset.filter_false,Finset.card_empty,
      Nat.cast_zero,zero_div]
    positivity

def machine : Machine X Tape (P × List Tape) bs.length where
  input i a := v.label i a.1 a.2
  step _ a raw := (a.1,a.2 ++ [raw])

variable (e : Fin bs.length × X → D) (inj : Function.Injective e)
    (submit : (D → Tape) → (Σ B, W B) → P)
    (stable : ∀ f g, (∀ x, x ∉ Set.range e → f x = g x) → submit f = submit g)

def plan (inj : Function.Injective e)
    (stable : ∀ f g, (∀ x, x ∉ Set.range e → f x = g x) → submit f = submit g) :
    Plan D X (P × List Tape) W bs.length where
  machine := v.machine
  embed := e
  inj := inj
  decode := v.decode
  init f leaf := (submit f leaf,[])
  stable f g h := by rw [stable f g h]

theorem budgeted (fit : Fits bs) : budget (v.plan e submit inj stable) :=
  ⟨fit.1,wide bs,(wide_count bs).le.trans fit.2,v.light_decode⟩

variable (f : D → Tape) (p : P)

def state := v.machine.run (f ∘ e) (p,[])

theorem succ (i : Fin bs.length) :
    v.state e f p (i.val+1) =
      ((v.state e f p i.val).1, (v.state e f p i.val).2 ++
        [f (e (i,v.machine.input i (v.state e f p i.val)))]) :=
  v.machine.run_step _ _ i

theorem shape (n : ℕ) (hn : n ≤ bs.length) :
    (v.state e f p n).1 = p ∧ (v.state e f p n).2.length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have h := ih (by omega)
    rw [v.succ e f p ⟨n,hn⟩]
    exact ⟨h.1,by simp only [List.length_append,List.length_singleton,h.2]⟩

def result (f : D → Tape) (p : P) : A :=
  (v.program p).run (v.state e f p bs.length).2

def History (log : Log) (s : Script A bs) (xs : List Tape) :=
  ∀ i : Fin xs.length, log xs[i.val] (s.current (xs.take i.val)).bad

private theorem snoc {log : Log} {s : Script A bs} {xs : List Tape} {y : Tape}
    (prior : History log s xs) (now : log y (s.current xs).bad) :
    History log s (xs ++ [y]) := by
  intro i
  by_cases h : i.val < xs.length
  · rw [List.getElem_append_left h,List.take_append_of_le_length h.le]
    exact prior ⟨_,h⟩
  have hi : i.val < xs.length + 1 := by simpa using i.isLt
  have eq : i = ⟨xs.length,by simp⟩ := Fin.ext (by dsimp; omega)
  subst i
  rw [List.getElem_append_right le_rfl,List.take_append_of_le_length le_rfl,List.take_length]
  simpa using now

theorem recorded (leaf : Σ B, W B) (n : ℕ) (hn : n ≤ bs.length) :
    History ((v.plan e submit inj stable).log f leaf) (v.program (submit f leaf))
      (v.state e f (submit f leaf) n).2 := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let i : Fin bs.length := ⟨n,hn⟩
    let a := v.state e f (submit f leaf) n
    rw [v.succ e f _ i]
    apply snoc (ih (by omega))
    refine ⟨i,rfl,?_⟩
    have h : a.1 = submit f leaf ∧ a.2.length = i.val := v.shape e f _ n (by omega)
    change ((v.program (submit f leaf)).current a.2).bad =
      (v.decode i (v.label i a.1 a.2)).bad
    rw [h.1,v.decoded _ _ _ h.2]

theorem runs (leaf : Σ B, W B) :
    Runs ((v.plan e submit inj stable).log f leaf)
      (v.program (submit f leaf)) (v.result e f (submit f leaf)) :=
  Runs.replay _ _ (v.shape e f _ _ le_rfl).2 (v.recorded e inj submit stable f leaf _ le_rfl)

def Cost (bs : List Bool) (bits : ℕ) := ∑ i, charge (wide bs) i ≤ 1 / (2:ℝ)^(bits+131)

theorem cost {bits : ℕ} : Cost bs bits ↔
    bs.length * (1/(2:ℝ)^294) + bs.count true * (1/(2:ℝ)^267) ≤ 1/(2:ℝ)^(bits+131) := by
  rw [Cost, total, wide_count]

include inj stable in
theorem priced [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q bits : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (cap : Cost bs bits)
    (win : P → A → Prop) (sound : ∀ p log a, Safe log → Runs log (v.program p) a → ¬ win p a) :
    success I adv ρ (fun oracle leaf =>
      win (submit oracle leaf) (v.result e oracle (submit oracle leaf))) ≤
        ENNReal.ofReal (1 / (2:ℝ)^bits) := by
  refine le_trans (success_mono I adv ρ _ _ ?_)
    (weighted (v.plan e submit inj stable) I adv ρ hq hQ qt qt' (wide bs) bits
      v.light_decode cap)
  exact fun oracle leaf h safe =>
    sound _ _ _ safe (v.runs e inj submit stable oracle leaf) h

include inj stable in
theorem quantum [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (fit : Fits bs)
    (win : P → A → Prop) (sound : ∀ p log a, Safe log → Runs log (v.program p) a → ¬ win p a) :
    success I adv ρ (fun oracle leaf =>
      win (submit oracle leaf) (v.result e oracle (submit oracle leaf))) ≤
        ENNReal.ofReal (1 / (2:ℝ)^130) := by
  refine transfer (v.plan e submit inj stable) I adv ρ hq hQ qt qt'
    (v.budgeted e inj submit stable fit) _ ?_
  exact fun oracle leaf h safe =>
    sound _ _ _ safe (v.runs e inj submit stable oracle leaf) h

end Format

end
end FormalProof4FHE.HasteBoots.HayateVerifier

module
public import FormalProof4FHE.HasteBoots.HayateCircuit
public import FormalProof4FHE.HasteBoots.HayateStops

@[expose] public section
/-!
# Knowledge states for an explicit-input public-coin experiment

An interaction has one prover message followed by one public random
tape per round. A message may include an entire oracle word. There is
no implicit instance, so the input and output relations are invariant
under proximity relaxation. The output relation is universal after
acceptance. The input witness contains all canonical gate traces,
including the claimed handoffs.

We check the state conditions and the existential-witness quantifier
of Definitions 3.5 and 3.6 of Chiesa et al., ePrint 2025/2166. The
backward extractor uses the public PBS evaluator once per gate. The
state may be inefficient. No computational cost model is assumed.
-/
namespace FormalProof4FHE.HasteBoots.HayateKnowledge

open HayateRadix (p)
open HayateProfiles (Tape)
open HayateCircuit (Claim)
open HayateChecks (Test)
open HayateTape (fraction)
open HayateQuantumFold (scalar)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000
set_option exponentiation.threshold 1024

variable {k : ℕ} {M : Type}

abbrev Witness (k : ℕ) := Fin k → CanonicalPBS.Trace p 1024
abbrev History (M : Type) := List (M × Tape)

def relation (c : Claim k) (w : Witness k) :=
  ∀ i, let x := c.statement.gate i
       (w i).accumulator = c.handoff i ∧
         CanonicalPBS.Relation 8 5 x.stride (by decide) x.key x.input (c.outputs i) (w i)

def canonical (c : Claim k) : Witness k :=
  fun i => let x := c.statement.gate i
           CanonicalPBS.makeTrace 8 5 x.stride x.key x.input

theorem witness (c : Claim k) (ok : c.faithful) : relation c (canonical c) := by
  intro i
  obtain ⟨t,eq,_,valid⟩ := ok i
  have same : t = canonical c i := HayateGate.Trace.agrees valid
  rw [← same]
  exact ⟨eq,valid⟩

theorem faithful (c : Claim k) (w : Witness k) (h : relation c w) : c.faithful :=
  fun i => ⟨w i,(h i).1,HayateGate.Trace.exactTrace (h i).2,(h i).2⟩

def bits : ℕ := 8 * (576 * 8)

set_option exponentiation.threshold 36864 in
theorem alphabet : Fintype.card Tape = 2^bits := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  exact (pow_mul (2:ℕ) 8 (576*8)).symm

/-- A full draw of random bits precedes sampling, sorting and any
    truncation. Only the raw verifier message is counted here. -/
theorem enough : 383 ≤ bits := by decide

def stopped (h : History M) (y : Tape) :=
  HayateStops.stop (scalar ((h.map Prod.snd).getLastD 0)) y

def flagged (bad : History M → M → Tape → Prop) (h : History M) :=
  ∃ i : Fin h.length, bad (h.take i.val) h[i.val].1 h[i.val].2

theorem append (bad : History M → M → Tape → Prop) (h : History M) (m : M) (y : Tape)
    (hit : flagged bad (h ++ [(m,y)])) : flagged bad h ∨ bad h m y := by
  obtain ⟨i,hi⟩ := hit
  by_cases lt : i.val < h.length
  · left
    refine ⟨⟨i.val,lt⟩,?_⟩
    rw [List.take_append_of_le_length lt.le,List.getElem_append_left lt] at hi
    exact hi
  have eq : i.val = h.length := by
    have := i.isLt
    simp only [List.length_append,List.length_singleton] at this
    omega
  right
  rw [List.take_append_of_le_length eq.le,List.getElem_append_right (by omega)] at hi
  simpa only [eq,List.take_length,Nat.sub_self,List.getElem_cons_zero] using hi

structure Verifier (M : Type) (k : ℕ) where
  rounds : ℕ
  positive : 0 < rounds
  test : Claim k → History M → M → Test
  accept : Claim k → History M → Prop

namespace Verifier

variable (v : Verifier M k) (c : Claim k) (h : History M) (m : M)

def bad (y : Tape) := stopped h y ∨ (v.test c h m).bad y

theorem rate : fraction (v.bad c h m) ≤ 1 / (2:ℝ)^266 := by
  have hsum : fraction (v.bad c h m) ≤
      fraction (stopped h) + fraction (v.test c h m).bad := by
    simp only [fraction,HayateFiatShamir.rate,← add_div]
    gcongr
    exact_mod_cast HayateSumcheck.either_le _ _ _ (fun _ h => h)
  exact hsum.trans ((add_le_add (HayateStops.rate _) (v.test c h m).small).trans (by norm_num))

def soundPath :=
  ∀ c h, h.length = v.rounds → v.accept c h → ¬ flagged (v.bad c) h → c.faithful

/-- The optional message records a pending prover move. -/
def state (pending : Option M) (w : Witness k) :=
  if h.length = v.rounds ∧ pending = none then v.accept c h
  else relation c w ∨ flagged (v.bad c) h

def extract (_ : History M) (_ : Witness k) := canonical c

def restoration (y : Tape) :=
  ∃ w : Witness k, ¬ v.state c h (some m) (extract c (h ++ [(m,y)]) w) ∧
    v.state c (h ++ [(m,y)]) none w

theorem initial (w : Witness k) :
    v.state c [] none w ↔ relation c w := by
  simp [state,flagged,ne_of_lt v.positive]

theorem prover (early : h.length < v.rounds) (w : Witness k) :
    ¬ v.state c h none w → ¬ v.state c h (some m) w := by
  simp [state,early.ne]

theorem terminal (full : h.length = v.rounds) (w : Witness k) :
    v.state c h none w ↔ v.accept c h := by simp [state,full]

theorem cover (ok : v.soundPath) (y : Tape) (hit : v.restoration c h m y) : v.bad c h m y := by
  obtain ⟨w,before,after⟩ := hit
  have no : ¬ relation c (canonical c) ∧ ¬ flagged (v.bad c) h := by
    simpa only [state,extract,Option.some_ne_none,and_false,ite_false,not_or] using before
  have marked : flagged (v.bad c) (h ++ [(m,y)]) := by
    by_contra miss
    apply no.1
    apply witness
    by_cases full : (h ++ [(m,y)]).length = v.rounds
    · exact ok _ _ full ((v.terminal c _ full w).mp after) miss
    have old : relation c w ∨ flagged (v.bad c) (h ++ [(m,y)]) := by
      simpa only [state,full,false_and,ite_false] using after
    exact faithful c w (old.resolve_right miss)
  exact (append _ _ _ _ marked).resolve_left no.2

theorem fraction_mono {Y : Type} [Fintype Y] (a b : Y → Prop) (sub : ∀ y, a y → b y) :
    fraction a ≤ fraction b := by
  simp only [fraction,HayateFiatShamir.rate]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,sub y (Finset.mem_filter.mp hy).2⟩

theorem step (ok : v.soundPath) :
    fraction (v.restoration c h m) ≤ 1 / (2:ℝ)^266 :=
  (fraction_mono (v.restoration c h m) (v.bad c h m) (v.cover c h m ok)).trans (v.rate c h m)

/-- The one-round error is maximized over pre-challenge histories.
    It is not summed over gates or rounds. -/
def RRBR :=
  (∀ c w, v.state c [] none w ↔ relation c w) ∧
  (∀ c h m w, h.length < v.rounds → ¬ v.state c h none w → ¬ v.state c h (some m) w) ∧
  (∀ c h w, h.length = v.rounds → (v.state c h none w ↔ v.accept c h)) ∧
  ∀ c h m, h.length < v.rounds → fraction (v.restoration c h m) ≤ 1/(2:ℝ)^266

theorem rrbr (ok : v.soundPath) : v.RRBR :=
  ⟨v.initial,fun c h m w early => v.prover c h m early w,
    fun c h w full => v.terminal c h full w,fun c h m _ => v.step c h m ok⟩

end Verifier
end
end FormalProof4FHE.HasteBoots.HayateKnowledge

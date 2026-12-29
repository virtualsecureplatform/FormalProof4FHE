module
public import FormalProof4FHE.HasteBoots.HayateLogGame
public import FormalProof4FHE.HasteBoots.HayateWired

@[expose] public section
/-!
# Integrity, trace recovery and remaining error budgets

An external check may use both functions. Its extra charge is the
mass of accepting paths outside the modeled check. For wired batches
this also includes disagreement with the batch statement or with the
selected wires. Honest plaintext error is charged separately.
-/
namespace FormalProof4FHE.HasteBoots.HayateIntegrity

open HayateProfiles (Tape)
open HayateSide (Visible)
open HayatePurification (Hash)
open HayateCircuit (Claim)
open HayateSecurity (fails)
open HayateTwoOracles (Program)
open HayateLogTransfer (chance mono)
open HayateQueryCosts (combined large usual)
open HayateWired (Submission)
open Protocol13NoPowSecurity (GoldPbsOutput)
open HayateExtractor (recover)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 21000
set_option exponentiation.threshold 1024

abbrev Event (D X B : Type) := (D → Tape) → Hash X → Visible X B → Prop

structure Decision (D X V : Type) (k : ℕ) where
  accept : (D → Tape) → Hash X → V → Prop
  claim : (D → Tape) → V → Claim k

abbrev Check (D X B : Type) (k : ℕ) := Decision D X (Visible X B) k

variable {D X B : Type} {i k o : ℕ} (a : Check D X B k)

def breach : Event D X B := fun f h v => a.accept f h v ∧ fails (a.claim f v)

def missed : Event D X B := fun f h v => a.accept f h v ∧ recover (a.claim f v) = none

theorem same : missed a = breach a := by
  funext f h v
  simp only [missed,breach,HayateExtractor.failure]

variable [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] [Fintype B] [DecidableEq B]
    (p : Program D Tape X B) (q : ℕ)

def Sound :=
  let error := chance p q (breach a)
  chance p q (missed a) = error ∧
  error ≤ combined q ∧ error ≤ 1/2^131 ∧ (q ≤ 2^64+2^40 → error ≤ 1/2^133)

theorem sound (hq : q ≤ 2 * (2^64+2^40)) (h : chance p q (breach a) ≤ combined q) : Sound a p q :=
  ⟨congrArg (chance p q) (same a),h,h.trans (large hq),fun l => h.trans (usual l)⟩

theorem split {u : Event D X B} (v w : Event D X B)
    (h : ∀ f g z, u f g z → v f g z ∨ w f g z) :
    chance p q u ≤ chance p q v + chance p q w := by
  unfold chance
  rw [← HayateAverage.add]
  refine HayateAverage.mono fun f => ?_
  rw [← HayateAverage.add]
  refine HayateAverage.mono fun g => ?_
  exact (HayateWave.mono (h f g) _).trans (HayateWave.split _ _ _)

variable (verify : Event D X B)

def gap : Event D X B := fun f h v => verify f h v ∧ ¬ a.accept f h v

theorem transfer :
    chance p q (fun f h v => verify f h v ∧ fails (a.claim f v)) ≤
      chance p q (gap a verify) + chance p q (breach a) := by
  apply split
  rintro f h v ⟨yes,bad⟩
  by_cases ok : a.accept f h v
  · exact .inr ⟨ok,bad⟩
  exact .inl ⟨yes,ok⟩

theorem budget (cost : ℝ) (h : Sound a p q)
    (extra : cost ≤ 7/2^131 ∨ q ≤ 2^64+2^40 ∧ cost ≤ 31/2^133) :
    cost + chance p q (breach a) ≤ 1/2^128 := by
  rcases extra with e|⟨l,e⟩
  · exact (add_le_add e h.2.2.1).trans (by norm_num)
  exact (add_le_add e (h.2.2.2 l)).trans (by norm_num)

theorem pq128 (h : Sound a p q)
    (extra : chance p q (gap a verify) ≤ 7/2^131 ∨
      q ≤ 2^64+2^40 ∧ chance p q (gap a verify) ≤ 31/2^133) :
    chance p q (fun f g z => verify f g z ∧ fails (a.claim f z)) ≤ 1/2^128 :=
  (transfer a p q verify).trans (budget a p q _ h extra)

abbrev Run (D X B : Type) (i k o : ℕ) :=
  (D → Tape) → Hash X → Visible X B → Submission i k o

variable (x : Run D X B i k o)

def wired : Event D X B := fun f h v =>
  a.accept f h v ∧ a.claim f v = (x f h v).batch ∧ (x f h v).matched

theorem wires :
    chance p q (fun f h v => wired a x f h v ∧ (x f h v).breach) ≤ chance p q (breach a) := by
  apply mono
  rintro f g v ⟨⟨ok,eq,matchWires⟩,bad⟩
  exact ⟨ok,eq.symm ▸ (x f g v).breach_failure matchWires bad⟩

def outside : Event D X B := fun f h v => verify f h v ∧ ¬ wired a x f h v

variable (plain : (D → Tape) → Hash X → Visible X B → (Fin o → GoldPbsOutput) → Prop)

def honest : Event D X B := fun f h v => ¬ plain f h v (x f h v).canonical

def failed : Event D X B := fun f h v =>
  verify f h v ∧ ((x f h v).breach ∨ ¬ plain f h v (x f h v).outputs)

theorem total :
    chance p q (failed verify x plain) ≤
      chance p q (outside a verify x) + chance p q (honest x plain) + chance p q (breach a) := by
  refine (split p q (fun f g z => outside a verify x f g z ∨ honest x plain f g z)
    (fun f g z => wired a x f g z ∧ (x f g z).breach) ?_).trans
    (add_le_add (split p q _ _ fun _ _ _ h => h) (wires a p q x))
  rintro f g z ⟨ok,bad⟩
  by_cases pass : wired a x f g z
  · by_cases wrong : (x f g z).breach
    · exact .inr ⟨pass,wrong⟩
    have eq : (x f g z).outputs = (x f g z).canonical :=
      by_contra fun ne => wrong (.inl (.inr ne))
    exact .inl (.inr (fun yes => bad.elim wrong (fun no => no (eq.symm ▸ yes))))
  exact .inl (.inl ⟨ok,pass⟩)

theorem wired_pq128 (h : Sound a p q)
    (extra : let cost := chance p q (outside a verify x) + chance p q (honest x plain)
             cost ≤ 7/2^131 ∨ q ≤ 2^64+2^40 ∧ cost ≤ 31/2^133) :
    chance p q (failed verify x plain) ≤ 1/2^128 :=
  (total a p q verify x plain).trans (budget a p q _ h extra)

end
end FormalProof4FHE.HasteBoots.HayateIntegrity

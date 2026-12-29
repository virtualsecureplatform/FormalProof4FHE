module
public import FormalProof4FHE.HasteBoots.HayateTerminal

@[expose] public section
/-!
# Replay coins do not depend on the list of received words

A batch, folding round or row loop may use the received words to
compute a test. Erasing the tests leaves the same coins and the
same submitted messages on every database, even on short tapes.
-/
namespace FormalProof4FHE.HasteBoots.HayateDraws

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates HayateChecks HayateSumcheck HayateWhir HayateScript
open HayateRepresentable (serial mapped)
open HayateLoop (loop Tests)
open HayateBundles (Code Matrix)
open HayateBatchScript (Batch)
open HayateRowTests (Gaps)
open HayateRowScript (Coins)
open WhirAgreement WhirSharedSumcheck
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 17000

def take : (k : ℕ) → List Tape → Bytes k
  | 0, _ => Fin.elim0
  | k+1, l => Fin.cons (l.headD 0) (take k l.tail)

variable {n j E b k d t r m q w : ℕ} {I : Type}

theorem wide (t : Test) (l : List Tape) :
    (Script.wide t).run l = l.headD 0 := by rw [Script.wide,Script.run,Script.run]

theorem narrow (t : Test) (cost : HayateCosts.light t.bad) (l : List Tape) :
    (Script.narrow t cost).run l = l.headD 0 := by rw [Script.narrow,Script.run,Script.run]

theorem small (bad : K → Prop) (cost : (Finset.univ.filter bad).card ≤ 2^88)
    (l : List Tape) : (Script.small bad cost).run l = l.headD 0 := narrow _ _ l

theorem point (a : Code n d) (ys : Matrix n r) (size : d ≤ 18) (l : List Tape) :
    (HayateRowScript.point a ys size).run l = l.headD 0 := small _ _ l

theorem sumcheck (C : I → Submodule K (Fin n → K)) (s : Book j) (line : Line C E)
    (size : E ≤ 2^74) (d k : ℕ) (eval : K[X] → Row) (v : Cube k → Fin n → K)
    (c : Claim) (msg : Messages k) (l : List Tape) :
    (HayateSumcheckScript.program C s line size d k eval v c msg).run l = take k l := by
  induction k generalizing eval c l with
  | zero => rfl
  | succ k ih =>
    rw [HayateSumcheckScript.program,Script.run.eq_def]
    dsimp only
    rw [mapped,ih,take]

theorem folding (f : Frame b k d t) (c : Claim) (l : List Tape) :
    (HayateWhirScript.fold f c).run l = take k l :=
  sumcheck _ _ _ _ _ _ _ _ _ _ _

theorem read (k : ℕ) (t : Tests k) (l : List Tape) :
    (loop k t).run l = take k l := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => rw [loop,Script.run,mapped,ih,take]

theorem batch {s : ℕ} (p : Batch d s m r q w) (a : Code n d) (ys : Matrix n r)
    (l : List Tape) : (p.program a ys).run l = p.trace (take (d+2) l) := by
  unfold HayateBatchScript.bill Batch.program
  rw [serial,mapped,read]
  cases l <;> rfl

def coins (r : ℕ) (l : List Tape) : Coins r :=
  ⟨take r l,(l.drop r).headD 0,(l.drop r).tail.headD 0⟩

theorem rows (a : Code n d) (ys : Matrix n r) (e : Gaps r) (size : n ≤ 2^21)
    (l : List Tape) : (HayateRowScript.program a ys e size).run l = coins r l := by
  unfold HayateRowScript.bill HayateRowScript.program
  rw [serial,read,serial,mapped,List.length_replicate]
  unfold coins
  cases l.drop r <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateDraws

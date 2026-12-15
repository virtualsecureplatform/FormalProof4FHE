module
public import FormalProof4FHE.HasteBoots.WhirHonestCovered

@[expose] public section
/-! Run the honest quadratic checks as a single oracle program.
Its result includes the actual scalar receipts used by the next round. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestQuadratic
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirSharedSumcheck (State alphaTag)
open WhirPublicRounds (values)
open WhirForkExecution (Check next scalar)
open WhirHonestExecute (Result input generate poly)
open WhirHonestCovered (Returns Enough draw done)
open WhirHonestStageRisk (seqCost scalarCost)
open NativeBabyBearLookupLogBudget (Entries)
noncomputable section

variable (pr : Digest) (round fuel : ℕ)

def program : (h : ℕ) → State K → ℕ → Input → Check (Result h)
  | 0, _, _, _ => .pure (some (Fin.elim0,Fin.elim0))
  | h+1, s, j, pre =>
    next (scalar pr fuel alphaTag (input round s j pre)) fun x =>
    next (program h (s.next (values (poly s)) x.2) (j+1) x.1) fun y =>
    .pure (some (Fin.cons (poly s) y.1,Fin.cons x y.2))

variable (w : World) (h : ℕ) (s : State K) (j : ℕ) (pre : Input)

theorem generated (log : List Observation) (pos : 0 < fuel) (ok : Enough w log pr fuel) :
    Returns w log (program pr round fuel h s j pre)
      (fun r => generate w pr round fuel h s j pre = some r) := by
  induction h generalizing s j pre with
  | zero => exact done _ _ _ rfl
  | succ h ih =>
    rw [program]
    apply WhirHonestCovered.seq w log (draw _ _ _ _ pos ok _ _)
    intro x hx
    apply WhirHonestCovered.seq w log (ih _ _ _)
    intro y hy
    apply done
    rw [generate,hx,Option.bind_some,hy]
    rfl

theorem budget : Entries (program pr round fuel h s j pre) w (h*(fuel+3)) := by
  induction h generalizing s j pre with
  | zero => exact Entries.pure _ _ _
  | succ h ih =>
    rw [program,Nat.succ_mul,Nat.add_comm (h*(fuel+3))]
    apply seqCost w (scalarCost _ _ _ _ _)
    intro x
    apply seqCost (v := 0) w (ih _ _ _)
    exact fun _ => Entries.pure _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestQuadratic

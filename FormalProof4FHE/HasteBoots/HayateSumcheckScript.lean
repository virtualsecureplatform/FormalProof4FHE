module
public import FormalProof4FHE.HasteBoots.HayateWhir
public import FormalProof4FHE.HasteBoots.HayateScript

@[expose] public section
/-!
# Reading the folding challenges in order

Each message is checked at the two Boolean endpoints. The scalar
obtained immediately afterwards is shared by the partial sum, the
weight vector, the candidate table and the received cosets.
-/
namespace FormalProof4FHE.HasteBoots.HayateSumcheckScript

open HayateGoldSix (K)
open HayateProfiles (Tape root)
open HayateCandidates HayateChecks HayateSumcheck HayateWhir HayateScript
open HayateQuantumFold (scalar)
open WhirAgreement WhirSharedSumcheck
open WhirCosetEvaluation (inverses)
open WhirFoldTransfer (vertices)
open Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

variable {n j E b k d t : ℕ} {I : Type}
    (C : I → Submodule K (Fin n → K)) (s : Book j)

def endpoints : (k : ℕ) → Claim → Messages k → Bytes k → Prop
  | 0, _, _, _ => True
  | k+1, c, msg, raw => boolean (msg 0) = c.sigma ∧
      endpoints k (c.next (msg 0) (scalar (raw 0))) (Fin.tail msg) (Fin.tail raw)

variable (line : Line C E) (size : E ≤ 2^74) (d : ℕ)

def program : (k : ℕ) → (K[X] → Row) → (Cube k → Fin n → K) → Claim → Messages k →
    Script (Bytes k) (List.replicate k false)
  | 0, _, _, _, _ => .done Fin.elim0
  | k+1, eval, v, c, msg =>
    .ask (HayateSumcheck.test C s line size c (d+k) eval (msg 0) v)
      (fun _ => HayateCosts.field _ ((risk_count C s line size c (d+k) eval (msg 0) v).trans
        (by decide))) (fun x =>
      (program k (fun p => fold (eval p) (scalar x)) (reduce v (scalar x))
        (c.next (msg 0) (scalar x)) (Fin.tail msg)).map (fun rest => Fin.cons x rest))

theorem recorded {log : Log} (k : ℕ) (eval : K[X] → Row) (v : Cube k → Fin n → K)
    (c : Claim) (msg : Messages k) (raw : Bytes k)
    (run : Runs log (program C s line size d k eval v c msg) raw)
    (pass : endpoints k c msg raw) : checked C s log d k eval v c msg raw := by
  induction k generalizing eval c with
  | zero => trivial
  | succ k ih =>
    rw [program] at run
    cases run with
    | ask _ _ _ x seen more =>
      obtain ⟨xs,hxs,rfl⟩ := Runs.map more
      rw [endpoints,Fin.cons_zero,Fin.tail_cons] at pass
      rw [checked,Fin.cons_zero,Fin.tail_cons]
      exact ⟨pass.1,seen,ih _ _ _ _ xs hxs pass.2⟩

end
end FormalProof4FHE.HasteBoots.HayateSumcheckScript

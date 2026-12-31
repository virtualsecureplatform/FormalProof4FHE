module
public import FormalProof4FHE.HasteBoots.HayateJointParent
public import FormalProof4FHE.HasteBoots.HayateBatchPrefix

@[expose] public section
/-! The projected sparse test at a request depends only on the
public requests, the transmitted coefficients through this round and
strictly earlier replies. There is no dependence on terminal targets
or opening answers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateCandidates.Book (unionRisk union_count)
open HayateQuantumBatchFold
open HayateChecks (Log Safe draw)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace Batch

open HayateBatchScript (Batch)
open HayateBatchPrefix (fixed marked)
open HayateLoop (Tests loop)
open HayateScript (Runs Script)

variable {i : Fin 6} {n d s m q w : ℕ} (a : Setup) (y : Word i n)
    (b c : HayateBatchScript.Batch d s m n q w)

theorem prefix_eq (j : Fin (d+2)) (h : HayateBatchPrefix.fixed b c j.val)
    (raw : Fin (d+2) → HayateProfiles.Tape) :
    risk a y (b.trace raw) j = risk a y (c.trace raw) j := by
  simp only [risk,marked b c raw _ j h]

theorem causal (j : Fin (d+2)) (x z : Fin (d+2) → HayateProfiles.Tape)
    (prior : ∀ k, k.val < j.val → x k = z k) :
    risk a y (b.trace x) j = risk a y (b.trace z) j := by
  have h (u : Tuple n) : (b.trace x).read (Trace.rows (d := d) u) j.val =
      (b.trace z).read (Trace.rows (d := d) u) j.val := by
    apply (verifier mark).causal
    intro k hk _
    exact congrArg HayateQuantumFold.scalar (prior k hk)
  simp only [risk,h]

theorem count_all (raw : Fin (d+2) → HayateProfiles.Tape) (j : Fin (d+2)) :
    (univ.filter (risk a y (b.trace raw) j)).card ≤ 2^88 := by
  refine (count a y _ j).trans ?_
  have hm := b.terms
  have hq := Nat.mul_le_mul b.queries b.width
  unfold HayateQuantumBatchFold.degree
  split_ifs <;> omega

def tests : Tests (d+2) := fun j xs =>
  HayateLoop.scalar _ (count_all a y b xs j)

theorem prior : HayateLoop.causal (tests a y b) := by
  intro j x z h
  exact congrArg draw (causal a y b j x z h)

def program : Script (Trace d s m n q w) (List.replicate (d+2) false) :=
  (loop (d+2) (tests a y b)).map b.trace

theorem recorded {log : Log} {p : Trace d s m n q w}
    (pass : Runs log (program a y b) p) :
    p.req = b.req ∧ p.sent = b.sent ∧ p.opened = b.opened ∧
      ∀ j, log (p.raw j) (draw (risk a y p j)) := by
  obtain ⟨x,h,rfl⟩ := Runs.map pass
  exact ⟨rfl,rfl,rfl,fun j => HayateLoop.recorded _ (prior a y b) h j⟩

end Batch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

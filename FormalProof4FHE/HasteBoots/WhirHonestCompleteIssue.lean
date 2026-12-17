module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteWritten
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteInstalled
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBudget

@[expose] public section
/-! Produce every prelude receipt from the sampled assignment and the two generated main wires. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteIssue
open InputIndexedOracle NativeTranscript
open WhirHonestCompleteCollect (base chosen sampled price)
open WhirHonestCompleteReceipt (caseAt)
open WhirHonestCompleteWritten (Headers replay stages)
open WhirHonestCompleteInstalled (target selected valid)
open WhirHonestCompleteBudget (total receipts)
open WhirHonestCompleteBody (body)
open WhirHonestCompletePair (Supplied)
open WhirHonestCompleteClear (Safe)
open WhirHonestMining (Good)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamPrice (cap)
open WhirHonestQueryInputs (fixed plans sources)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestEarlyRoots (Separate)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire)
noncomputable section

variable (u : Request) (ok : u.table.ready = true) (w : World)

abbrev job := chosen u ok w
abbrev assignment := target u.advice.aux u.layout (fixed (base u ok)) w (job u ok w)
abbrev recipe := selected (fixed (base u ok)) w (job u ok w)

structure Static : Prop where
  first : FirstOnly u.layout
  sep : Separate u.layout
  attempts : 0 < (base u ok).c.attempts
  route : WhirHonestCheckedRoutes.test (base u ok).c = true
  stable : ∀ r, WhirHonestStableRows.test (fixed (base u ok)) (plans (base u ok) r) r = true
  result : (base u ok).claim.output = WhirPbsRelation.result (base u ok).claim

section
open WhirFixedAssignment (Fixed compiled)
open WhirHonestQuerySchedule (Job)
open WhirHonestQuerySelector (installed)
open WhirHonestCompiledWriter (Valid)
variable {S R : Type} {q e : ℕ} (aux : WhirOodBinding.Auxiliary S R q e)
    (layout : WhirHonestLayout.Layout) (f : Fixed) (j : Job f)

abbrev current := compiled (installed aux layout f w j)

structure Frames (z : Parent) (g : Wire (current w aux layout f j).k) : Prop where
  parent : WhirHonestCompleteWritten.a (target aux layout f w j) (selected f w j) w aux layout j.h = z
  frame : j.h.body = body g
  heads : ∀ m n, Headers (target aux layout f w j) (selected f w j) w aux layout j.h m n

set_option maxHeartbeats 850000 in
theorem evidence (z : Parent) (g : Wire (current w aux layout f j).k)
    (hl : 0 < f.base.gl) (hr : 0 < f.base.gr)
    (frames : Frames w aux layout f j z g)
    (built : ∃ m n, Valid (target aux layout f w j) (selected f w j) w aux layout j.h m n) :
    (∃ xs, WhirHonestCompletePrelude.Branches (current w aux layout f j) hl hr w z (body g) xs ∧
      xs.length ≤ WhirHonestCompleteBudget.lookup (current w aux layout f j)) ∧
    ∃ i k, WhirHonestCompleteLogs.Pair w (current w aux layout f j) z i k := by
  obtain ⟨m,n,verified⟩ := built
  rw [← frames.parent,← frames.frame]
  exact ⟨replay (target aux layout f w j) (selected f w j) w aux layout j.h m n hl hr verified (frames.heads m n),stages (target aux layout f w j) (selected f w j) w aux layout j.h m n verified⟩
end

variable (z : Parent) (g : Wire (caseAt u ok w).k) (l r : List Observation)

structure Written : Prop where
  hl : 0 < (caseAt u ok w).gl
  hr : 0 < (caseAt u ok w).gr
  bound : total (caseAt u ok w) (price u ok) ≤ cap
  frames : Frames w u.advice.aux u.layout (fixed (base u ok)) (job u ok w) z g
  main : Supplied (caseAt u ok w) hl hr z w l r

set_option maxHeartbeats 600000 in
theorem issued (pre : Static u ok) (hit : sampled u ok w) (data : Written u ok w z g l r)
    (pos : 0 < (caseAt u ok w).fuel)
    (x : Safe (caseAt u ok w).d (caseAt u ok w).fuel w l)
    (y : Safe (caseAt u ok w).d (caseAt u ok w).fuel w r)
    (good : Good (if (caseAt u ok w).pow18 then 18 else 17) 267 w) :
    WhirHonestCompleteStart.Receipts w z (caseAt u ok w) g (price u ok) := by
  let i := base u ok
  have built := valid u.advice.aux u.layout (fixed i) w (plans i) (job u ok w)
    pre.attempts pre.route (sources i) pre.stable pre.result pre.first pre.sep u.fields hit
  obtain ⟨br,st⟩ := evidence w u.advice.aux u.layout (fixed i) (job u ok w) z g data.hl data.hr data.frames built
  exact receipts _ _ _ _ _ data.hl data.hr l r pos x y good br st data.main data.bound

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteIssue

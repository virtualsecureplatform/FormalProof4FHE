module
public import FormalProof4FHE.HasteBoots.HayateReference
public import FormalProof4FHE.HasteBoots.HayatePayload

@[expose] public section
/-!
# Ordered parent frames in the recorded command experiment

The prefix property is obtained from the command semantics. No
comparison of equal claims or of the decoded outputs is needed.
-/
namespace FormalProof4FHE.HasteBoots.HayateBookOrder

open InputIndexedOracle (Input World)
open NativeRootMessage (Digest)
open TranscriptFrame (lengthLimit)
open HayateByteDomain (left)
open HayateArchive (Book calls cache book ids capture)
open HayateHistory (Page read)
open HayateParentOrder (Earlier)
open HayateXofReader (run Verifier)
open HayateCommands (Driver verifier)
open HayateReference (finish)
open HayateCommandRun (begin)
open HayatePayload (parent fields atSlot)
open WhirMultiProof (Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

variable {n : ℕ} {S : Type}

def Ordered (b : Book n) := ((calls b).map (left n)).Pairwise (Earlier (cache b))

theorem sorted (v : Verifier n S) (w : World) (s : S) (t : ℕ) {c : HayateFlow.Cursor}
    (walk : HayateFlow.Walk w (HayateCallList.asked v w s t) c)
    (free : ¬ Collision (cache (book v w s t))) : Ordered (book v w s t) := by
  rw [HayateArchive.log] at free
  have path : HayateFlow.Walk w (HayateCallList.asked (capture v) w (s,[]) t) c := by
    rw [HayateReference.asked]
    exact walk
  have h := (HayateLedger.valid path free (HayateCallList.logged _ _ _ _)).ordered
  rw [Ordered,HayateArchive.log,HayateArchive.list,← HayateArchive.same,HayateCallList.names]
  exact h

theorem commands (p : Driver S) (app : Input) (fit : app.length < lengthLimit)
    (isParent : app ≠ HayateChildren.app) (w : World) (s : Digest × S) (t : ℕ)
    (verify : S → Prop) (pass : finish verify (run (verifier n p) w (begin app s) t))
    (free : ¬ Collision (cache (book (verifier n p) w (begin app s) t))) :
    Ordered (book (verifier n p) w (begin app s) t) := by
  cases e : run (verifier n p) w (begin app s) t with
  | none => simp [e,finish] at pass
  | some u =>
    rw [e] at pass
    cases u with
    | pending => exact False.elim pass
    | ready c z =>
      exact sorted _ _ _ _ (c := c) (HayateCommandRun.valid n p app fit isParent w s t e) free

variable {b : Book n} {domain : 34 ≤ n} {o p : ℕ} {xs ys : List Bool}
    {i : Fin xs.length} {j : Fin ys.length} {z y : Page}

theorem pages (h : Ordered b) (lt : o+i.val < p+j.val) (last : p+j.val < (calls b).length)
    (a : (read (left n (ids b domain o xs i))).read (cache b) = some z)
    (d : (read (left n (ids b domain p ys j))).read (cache b) = some y) :
    parent z <+: parent y := by
  have first := lt.trans last
  have ok := List.pairwise_iff_getElem.mp h _ _ (by simpa using first) (by simpa using last) lt
  rw [List.getElem_map,List.getElem_map] at ok
  simp only [ids,HayateCalls.names,List.getElem?_eq_getElem first,List.getElem?_eq_getElem last,
    Option.getD_some] at a d
  exact ok z y a d

theorem retained (le : parent z <+: parent y) {label : String} {slot : ℕ} {bytes : Input}
    (ok : atSlot (parent z) label slot = some bytes) :
    atSlot (parent y) label slot = some bytes := by
  obtain ⟨tail,eq⟩ := le
  have bound : slot < (fields label (parent z)).length :=
    List.getElem?_eq_some_iff.mp ok |>.choose
  unfold atSlot
  rw [← eq,show fields label (parent z ++ tail) = fields label (parent z) ++ fields label tail
    from List.filterMap_append, List.getElem?_append_left bound]
  exact ok

end
end FormalProof4FHE.HasteBoots.HayateBookOrder

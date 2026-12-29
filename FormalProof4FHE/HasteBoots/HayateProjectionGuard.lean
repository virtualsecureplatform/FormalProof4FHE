module
public import FormalProof4FHE.HasteBoots.HayateGateProjection

@[expose] public section
/-!
# Checking the lookup point and gate projection in the log reader

The matrix and all sums are determined by the pre-opening history
and the declaration on the parent. Values for an alias must agree
at its one retained position. Recovering the parent answers from a
single bank transports the entire projection check to that bank.
-/
namespace FormalProof4FHE.HasteBoots.HayateProjectionGuard

open HayateReadRows (Plan)
open HayateProfiles (Tape)
open HayateLocations (Version)
open HayateHistory (Page)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid)
open HayateDeferredParser (dimension readEntry)
open HayateDeferredEval (Correct)
open HayateReadOpening (Entry)
open HayateTerminalAnswers (Data useAt recorded computed field rows each_iff transport)
open HayateTerminalMessages (finished exact_bytes)
open HayateGateProjection (Query Checked Local Values PostedSum target)
open HayateLookupPoint (time)
open HayateAtomic (F)
open HayateScalarMatrix (vector element)
open HayatePayload (atSlot)
open HayateFirstSource (count)
open NativeRootMessage (Digest)
open WhirBatchFold (Bank)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 18000

variable {r k e : ℕ} {p : Plan r} {ver : Version} {ctx : Digest} {lift : Bool}
    {u : Source p} {entry : Entry r} {z : Page} {l : List Tape}

def Guard (p : Plan r) (ver : Version) (k e : ℕ) (ctx : Digest) (lift : Bool)
    (z : Page) (l : List Tape) :=
  ∀ u, readSource p ctx lift z = some u →
    time lift k e ≤ l.length ∧ Query u lift k e l ∧
      Checked p ver lift k e z l (useAt u (recorded u))

theorem recovered (guard : Guard p ver k e ctx lift z l)
    (sent : readEntry p ctx lift k z = some entry)
    {a : Bank F r} (ok : Correct entry a (dimension lift)) :
    time lift k e ≤ l.length ∧ ∃ u : Source p, readSource p ctx lift z = some u ∧
      Query u lift k e l ∧ ∃ h : Valid u lift,
        Checked p ver lift k e z l (useAt u (computed u h a)) := by
  obtain ⟨u,read,h,all⟩ := HayateDeferredTop.parent a sent ok
  obtain ⟨ready,q,test⟩ := guard u read
  exact ⟨ready,u,read,q,h,transport u all _ test⟩

theorem unique {v : Data u} {a b : Values lift k}
    (ha : Local p ver (useAt u v) a) (hb : Local p ver (useAt u v) b) : a = b := by
  funext g j
  obtain ⟨_,hx,ex⟩ := ha g j
  obtain ⟨_,hy,ey⟩ := hb g j
  exact HayateScalarMatrix.injective
    (ex.symm.trans ((HayateTerminalRecovery.consistent hx hy).trans ey))

theorem child {a : Values lift k} (post : PostedSum z l e a) :
    ∃ c, atSlot (finished z lift) "Mult-GKR terminal sources v1" 0 = some (rows.encode c) ∧
      c.val.length = count lift ∧ ∀ j : Fin (count lift), ∃ w, c.val[j.val]? = some w ∧
        w.val.length = 8 ∧ HayateScalarMatrix.Padded (field w) ∧
        element (field w) = target l e a j := by
  obtain ⟨c,bytes,test⟩ := (exact_bytes ..).mp post
  obtain ⟨size,ok⟩ := (each_iff ..).mp test
  refine ⟨c,bytes,size,fun j => ?_⟩
  obtain ⟨w,read,wide,encoded⟩ := ok j.val j.isLt
  refine ⟨w,read,wide,?_⟩
  rw [encoded j.isLt]
  exact ⟨HayateScalarMatrix.pad _,HayateScalarMatrix.read _⟩

end
end FormalProof4FHE.HasteBoots.HayateProjectionGuard

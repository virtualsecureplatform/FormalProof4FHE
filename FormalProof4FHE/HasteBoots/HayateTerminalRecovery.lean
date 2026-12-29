module
public import FormalProof4FHE.HasteBoots.HayateTerminalMessages

@[expose] public section
/-!
# Terminal values backed by a successful sparse opening

Replace every earlier answer reference by the value computed on a
bank of recovered rows. This covers repeated, direct and stacked
table positions. For a stacked lookup the combined GKR vector
has a separate extension-field projection equation.
-/
namespace FormalProof4FHE.HasteBoots.HayateTerminalRecovery

open HayateLocations (Version)
open HayateReadRows (Plan)
open HayateNativeReader (Context)
open HayateTerminalAnswers (Row Data useAt recorded computed field Each each_iff transport)
open HayateTerminalMessages (Checks start Posted directLookup finished)
open HayateFirstSource (count ids table pos same_position)
open HayateStageView (equal)
open HayateDeferredLayout (Source readSource sub item)
open HayateDeferredStages (Valid Slot queries)
open HayateDeferredParser (dimension readEntry)
open HayateDeferredEval (Correct)
open HayateReadOpening (Entry)
open HayateHistory (Page)
open HayatePayload (atSlot)
open WhirBatchFold (Bank)
open HayateAtomic (F)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 19000

variable {r k : ℕ} {p : Plan r} {ver : Version} {ctx : Digest} {z : Page}
    {lift : Bool} {u : Source p} {e : Entry r}

/-- The product and key lists use precisely the same matrices. -/
def Shared (u : Source p) (lift : Bool) (k : ℕ) :=
  ∃ a, u.claim.2.1.val[start lift k]? = some a ∧
    u.claim.2.1.val[start lift k+1]? = some a

theorem common (h : Shared u lift k) (s t : Slot u)
    (hs : s.val = start lift k) (ht : t.val = start lift k + 1) :
    queries u s = queries u t := by
  obtain ⟨a,ha,hb⟩ := h
  simp only [queries,sub,item,hs,ht,ha,hb]

def Guard (p : Plan r) (ver : Version) (k : ℕ) (ctx : Digest) (lift : Bool) (z : Page) :=
  ∀ u, readSource p ctx lift z = some u →
    Shared u lift k ∧ Checks p ver k lift z (useAt u (recorded u))

theorem backed (guard : Guard p ver k ctx lift z)
    (read : readEntry p ctx lift k z = some e)
    {a : Bank F r} (ok : Correct e a (dimension lift)) :
    ∃ u : Source p, readSource p ctx lift z = some u ∧ Shared u lift k ∧
      ∃ h : Valid u lift, Checks p ver k lift z (useAt u (computed u h a)) := by
  obtain ⟨u,sent,h,all⟩ := HayateDeferredTop.parent a read ok
  obtain ⟨shared,tests⟩ := guard u sent
  exact ⟨u,sent,shared,h,transport u all _ tests⟩

theorem consistent {data : Data u} {s j q : ℕ} {x y : Row}
    (a : useAt u data s j q x) (b : useAt u data s j q y) : field x = field y := by
  obtain ⟨_,i,t,m,rfl,rfl,rfl,h⟩ := a
  exact h.symm.trans ((HayateTerminalAnswers.at_index ..).mp b).2

theorem repeated {data : Data u} (sent : directLookup p lift z (useAt u data)) :
    ∃ values,
      atSlot (finished z lift) "Mult-GKR terminal sources v1" 0 =
        some (HayateTerminalAnswers.rows.encode values) ∧
      values.val.length = count lift ∧
      ∀ i < count lift, ∀ j < count lift,
        equal p (table lift i) (table lift j) = true →
        ∃ x y, values.val[i]? = some x ∧ values.val[j]? = some y ∧ field x = field y := by
  obtain ⟨values,msg,ok⟩ := (HayateTerminalMessages.exact_bytes ..).mp sent
  obtain ⟨size,entries⟩ := (each_iff ..).mp ok
  refine ⟨values,msg,size,?_⟩
  intro i hi j hj same
  obtain ⟨x,hx,fx⟩ := entries i hi
  obtain ⟨y,hy,fy⟩ := entries j hj
  rw [same_position _ same] at fx
  exact ⟨x,y,hx,hy,consistent fx fy⟩

end
end FormalProof4FHE.HasteBoots.HayateTerminalRecovery

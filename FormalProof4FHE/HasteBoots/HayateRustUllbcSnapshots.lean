module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReplay

@[expose] public section
/-!
# Recover identical intermediate heaps from the one reply a release block uses
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSnapshots

open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service Request Reply prepare respond compute)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave checked success)
open HayateRustUllbcConditions (source)
open HayateRustUllbcDriver
open HayateRustUllbcReceipt (atState Account called)
open HayateRustUllbcCapture (Segment capture)
open HayateRustUllbcReplay (Good inherited replay)
open HayateRustUllbcPhases (Phase phases callsLast invoked ending)
open HayateRustUllbcCapture (Write collect first captured)
open HayateRustUllbcBlock (independent beforeExit flush)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem out : Heap} {s t : S} {lib : Service} {cleanup : Dispose}
    {i j k fuel gas : Nat} {pc : Option Nat} {inv : Invocation} {bb : BasicBlock}
    {req : Request} {reply : Reply}
    {h : Handler S} {ev : Option Receipt} {term : End} {res : Next S}
    {other : Service} {xs ys : List Write} {after : Heap} {ps : List Phase}
    {u v : Segment}
/-- The only phase sensitive to an external service is the last
    invocation. Its output is fixed by the post-call heap. -/
theorem writes (late : callsLast ps) (left : collect lib ps mem = some (xs,out))
    (right : collect other ps mem = some (ys,after))
    (same : ∀ inv ∈ ps.filterMap invoked, out = after) : xs = ys ∧ out = after := by
  induction ps generalizing mem xs ys with
  | nil => cases left; cases right; exact ⟨rfl,rfl⟩
  | cons p ps ih =>
    obtain ⟨next,xs₀,x,more,rfl⟩ := first left
    obtain ⟨next',ys₀,y,more',rfl⟩ := first right
    by_cases hit : ∃ v, p.action = .invoke v
    · obtain ⟨v,eq⟩ := hit
      have empty := late.1 v eq
      have endEq := same v (List.mem_filterMap.mpr ⟨p,List.mem_cons_self,by rw [invoked,eq]⟩)
      subst ps
      cases more
      cases more'
      cases endEq
      exact ⟨rfl,rfl⟩
    · have atHead := independent (lib := lib) (other := other) (mem := mem)
        (p := p) (fun v eq => hit ⟨v,eq⟩)
      cases Option.some.inj (x.symm.trans (atHead.trans y))
      obtain ⟨eq,sameOut⟩ := ih late.2 more more' (by
        intro v hv
        exact same v (by rw [List.filterMap_cons]; split <;> simp [hv]))
      exact ⟨congrArg (List.cons _) eq,sameOut⟩
theorem after_call {j unwind : Nat} (exit : bb.exit = .call inv j unwind)
    (ok : capture lib cleanup i bb mem = some u) : u.last = u.out := by
  have tail := (captured ok).2
  have flush_eq : beforeExit i bb u.last = u.last := by
    unfold beforeExit
    dsimp only [ending]
    simp only [exit]
    cases HayateRustUllbcProjection.callee HayateRustSource.releaseLayout
        (HayateRustSource.siteHooks i bb.number) inv <;> rfl
  rw [flush_eq,exit,leave] at tail
  exact (Prod.mk.inj (Option.some.inj tail)).2

theorem unique
    (left : capture lib cleanup i bb mem = some u)
    (right : capture other cleanup i bb mem = some v)
    (dest : u.next = v.next) (same : u.out = v.out) : u = v := by
  have same_last : ∀ inv ∈ (phases i bb).filterMap invoked, u.last = v.last := by
    rw [HayateRustUllbcPhases.unique]
    intro inv₀ seen
    cases exit : bb.exit <;> rw [exit] at seen <;> try contradiction
    exact (after_call exit left).trans (same.trans (after_call exit right).symm)
  obtain ⟨w,l⟩ := writes (HayateRustUllbcPhases.ready i bb)
    (captured left).1 (captured right).1 same_last
  cases u
  cases v
  rw [Segment.mk.injEq]
  exact ⟨w,l,dest,same⟩
theorem same_capture (ok : block h cleanup i bb mem s = some res) (good : Good i res.pc res.heap)
    (actual : capture (atState h i bb.number s) cleanup i bb mem = some u)
    (hit : Matches lib res.receipt) :
    capture lib cleanup i bb mem = some u := by
  have run := replay ok good (HayateRustUllbcReplay.charged ok).matches
  rw [← HayateRustUllbcCapture.erase,actual,Option.map_some] at run
  obtain ⟨p,q⟩ := Prod.mk.inj (Option.some.inj run)
  obtain ⟨v,got,r,t⟩ := HayateRustUllbcReplay.captured ok good hit
  exact got.trans (congrArg some (unique got actual (r.trans p.symm) (t.trans q.symm)))
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSnapshots

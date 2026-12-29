module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStack

@[expose] public section
/-!
# Read the child execution, return and exact updates from a caller's ordinary invocation
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackReturn

open HayateRustSource (sourceBody count siteHooks)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcDriver (run Handler)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcExit (Dispose checked success)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcMirror (enter)
open HayateRustUllbcWriteback (reply reply_iff)
open HayateRustUllbcRelocate (value push)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustMir (SiteRef)
open HayateRustUllbcStack
open HayateRustUllbcCallees (selected arity)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcEffects (effects follow)
open HayateRustUllbcStore (write)
open HayateRustUllbcWriteback (paths)
open HayateRustUllbcRelocate (address)
open HayateRustUllbcDriver (Receipt invoke answer)
open HayateRustUllbcBranchReads (present)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k u fuel depth : Nat} {s t : S} {cleanup : Dispose}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {mem final after : Heap} {values : List Datum} {ref : SiteRef}
variable {lib : Imports S} {ev : Option Receipt} {out changed : Heap}
theorem success_push (v : Datum) : success (value push v) = success v := by
  cases v <;> try rfl
  rename_i id tag xs
  cases tag with
  | none => rfl
  | some n =>
    cases n <;> try rfl
    cases xs with
    | nil => rfl
    | cons x tail => cases tail <;> cases x <;> rfl

theorem result (ok : Frame lib cleanup fuel depth i s mem values final ans t) :
    final (.localSlot 0) = value push ans.value :=
  present (reply_iff.mp ok.returned).1

theorem good_iff (ok : Frame lib cleanup fuel depth i s mem values final ans t) :
    Good i none final ↔ (checked i = true → success ans.value = true) := by
  simp only [Good,result ok,success_push,true_implies]

/-- All the heaps here are fixed by running the caller's terminator:
    before moving operands, after moving them, at child return, after
    mutable writeback and after assigning the destination. -/
structure Returned (lib : Imports S) (cleanup : Dispose) (fuel depth k : Nat)
    (s : S) (after : Heap) (req : Request) (inv : Invocation) (out : Heap) (t : S)
    (ev : Option Receipt) (d : Nat) (final changed : Heap) (ans : Reply) : Prop where
  lower : depth = d+1
  frame : Frame lib cleanup fuel d k s after req.values final ans t
  record : ev = some ⟨after,req,ans⟩
  updates : effects after req.values ans.changes = some changed
  assigned : write changed inv.dest ans.value = some out

variable {d : Nat}

theorem Returned.borrows
    (ret : Returned lib cleanup fuel depth k s after req inv out t ev d final changed ans) :
    ∀ p ∈ paths k, ∃ a v, (follow after req.values p).bind Datum.target = some a ∧
      a.load changed = some v ∧ (address push a).load final = some (value push v) :=
  (HayateRustUllbcReturnHeap.exact_writeback ret.frame.returned ret.updates).2

theorem performed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (args : prepare mem inv = some (req,after))
    (entry : implementation i bb.number req.func = some k)
    (ran : invoke (handler lib cleanup fuel depth) i bb.number s mem inv = some (out,t,ev)) :
    ∃ d final changed ans,
      Returned lib cleanup fuel depth k s after req inv out t ev d final changed ans := by
  obtain ⟨_,_,_,x,kind⟩ := arity top hit term args entry
  rw [invoke,args] at ran
  simp only [Option.bind_eq_bind,Option.bind_some,answer,kind] at ran
  obtain ⟨⟨_,_,_⟩,gave,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨r,st⟩,sent,eq⟩ := Option.bind_eq_some_iff.mp gave
  cases eq
  obtain ⟨d,post,lower,ok⟩ := (internal_iff entry).mp sent
  obtain ⟨v,valid,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨changed,wrote,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dest,assigned,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact ⟨d,post,changed,r,lower,ok,rfl,wrote,by rw [present valid]; exact assigned⟩

theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (site : primary (siteHooks i bb.number) = some ref)
    (body : target i ref = .body k)
    (ran : invoke (handler lib cleanup fuel depth) i bb.number s mem inv = some (out,t,ev)) :
    ∃ req after d final changed ans, prepare mem inv = some (req,after) ∧
      Returned lib cleanup fuel depth k s after req inv out t ev d final changed ans := by
  cases args : prepare mem inv with
  | none => rw [invoke,args] at ran; contradiction
  | some pair =>
    obtain ⟨req,after⟩ := pair
    have h := (selected top hit term args).mpr ⟨ref,site,body⟩
    obtain ⟨d,post,updated,r,done⟩ := performed top hit term args h ran
    exact ⟨req,after,d,post,updated,r,rfl,done⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackReturn

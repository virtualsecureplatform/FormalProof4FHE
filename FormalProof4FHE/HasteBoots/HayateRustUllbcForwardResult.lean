module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardArguments
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackReturn
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResultCall

@[expose] public section
/-!
# The result slot of a forwarding frame after its nested call
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcForwardResult

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum Address)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt Next block run call invoke)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcForwardSites (Selected sends)
open HayateRustUllbcForwardTransfer (checked_sites transition)
open HayateRustUllbcForwardFrames (raw Held args initial)
open HayateRustUllbcForwardArguments (AtCall liftArgs blockArgs)
open HayateRustUllbcCall (Request Reply prepare prepared)
open HayateRustUllbcStack (Imports handler Frame)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcMirror (enter)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 25000

variable {S : Type} {lib : Imports S} {h : Handler S} {cleanup : Dispose}
    {i j k n d gas fuel depth : Nat} {pc : Option Nat} {bb : BasicBlock}
    {mem base cur after post : Heap} {r : Next S} {s t : S} {xs : List Datum}
    {inv : Invocation} {req : Request} {ans : Reply} {p q : Address}
    {mode idx size len : Nat}

theorem finish (safe : SafeDrop cleanup) (sel : Selected i) (sent : ready i pc = true)
    (ran : run h cleanup i gas pc mem s = some (post,t)) :
    post (.localSlot 0) = mem (.localSlot 0) := by
  induction gas generalizing pc mem s with
  | zero => cases pc <;> cases ran; rfl
  | succ n ih =>
    cases pc with
    | none => cases ran; rfl
    | some j =>
      obtain ⟨b,r,hit,step,tail⟩ := HayateRustUllbcDriver.split ran
      have num := source_number hit
      subst j
      obtain ⟨next,keep⟩ := transition safe sel hit step
      simp only [sends,sent,Bool.true_or] at next keep
      exact (ih next tail).trans (keep trivial)

def reports (k : Nat) (inv : Invocation) :=
  inv.dest.direct == some 0 && match inv.func with
  | .direct f _ => f == (sourceBody k).decl && decide (k < count)
  | _ => false

def site (i j k : Nat) :=
  match (raw i j).exit with
  | .call inv nxt _ => reports k inv && ready i (some nxt)
  | _ => false

theorem installed (ok : reports k inv = true) (used : prepare cur inv = some (req,after)) :
    inv.dest.direct = some 0 ∧ implementation i j req.func = some k := by
  obtain ⟨dst,hit⟩ := Bool.and_eq_true _ _ |>.mp ok
  refine ⟨beq_iff_eq.mp dst,?_⟩
  obtain ⟨_,_,m,func,_⟩ := prepared used
  cases eq : inv.func <;> rw [eq] at hit func <;> try contradiction
  rw [HayateRustUllbcCall.resolve] at func
  rw [← (Prod.mk.inj (Option.some.inj func)).1]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hit
  rw [hit.1]
  exact HayateRustUllbcTargets.of_body hit.2

def Called (lib : Imports S) (cleanup : Dispose) (fuel depth i j k : Nat) (mem post : Heap) :=
  ∃ req after n last ans s t, depth = n+1 ∧ AtCall i j mem req after ∧
    Frame lib cleanup fuel n k s after req.values last ans t ∧ post (.localSlot 0) = ans.value

theorem child (safe : SafeDrop cleanup) (sel : Selected i) (ok : site i j k = true)
    (ran : run (handler lib cleanup fuel depth) cleanup i gas (some j) mem s = some (post,t)) :
    Called lib cleanup fuel depth i j k mem post := by
  cases gas with
  | zero => contradiction
  | succ n =>
    obtain ⟨b,r,hit,step,tail⟩ := HayateRustUllbcDriver.split ran
    have eq : raw i j = b := by rw [raw,hit]; rfl
    have num := source_number hit
    rw [site,eq] at ok
    obtain ⟨cur,out,body,called,exit⟩ := completed step
    cases term : b.exit <;> rw [term] at ok called exit <;> try contradiction
    rename_i inv nxt err
    obtain ⟨reports₀,done⟩ := (Bool.and_eq_true _ _).mp ok
    have go : (some (some nxt,out) : Option (Option Nat × Heap)) = some (r.pc,r.heap) := exit
    obtain ⟨pc₀,out₀⟩ := Prod.mk.inj (Option.some.inj go)
    have cont := finish safe sel (pc₀ ▸ done) tail
    rw [← out₀] at cont
    rw [call] at called
    have args : ∃ req after, prepare cur inv = some (req,after) := by
      rw [invoke] at called
      obtain ⟨⟨a,m⟩,used,_⟩ := Option.bind_eq_some_iff.mp called
      exact ⟨a,m,used⟩
    obtain ⟨a,m,used⟩ := args
    obtain ⟨slot,target⟩ := installed (i := i) (j := j) reports₀ used
    rw [← num] at target
    have top := (HayateRustUllbcDigestReturns.at_method
      (HayateRustUllbcForwardSites.digest sel)).1
    obtain ⟨d,last,changed,answer,ret⟩ := HayateRustUllbcStackReturn.performed
      top (source_mem hit) term used target called
    exact ⟨a,m,d,last,answer,s,r.state,ret.lower,
      ⟨cur,inv,nxt,err,by rw [eq]; exact body,by rw [eq]; exact term,used⟩,
      ret.frame,cont.trans (HayateRustUllbcResultCall.assigned slot ret.assigned)⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcForwardResult

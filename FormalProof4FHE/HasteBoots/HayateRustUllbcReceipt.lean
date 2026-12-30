module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDriver

@[expose] public section
/-!
# Identify the one library reply consumed at a stateful block boundary
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReceipt

open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcCall (Service Request Reply prepare respond compute)
open HayateRustUllbcStore (write)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcExit (Dispose leave checked success)
open HayateRustUllbcConditions (source)
open HayateRustUllbcDriver
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {mem out : Heap} {s t : S} {lib : Service} {cleanup : Dispose}
    {i j k fuel gas : Nat} {pc : Option Nat} {inv : Invocation} {bb : BasicBlock}
    {req : Request} {reply : Reply}
    {h : Handler S} {ev : Option Receipt} {term : End} {res : Next S}
def atState (h : Handler S) (i j : Nat) (s : S) : Service :=
  fun mem req => (h i j s mem req).map Prod.fst
/-- A receipt identifies exactly the evaluated request, returned
    reply and state transition. A built-in leaves the state unchanged. -/
def Account (h : Handler S) (i j : Nat) (s t : S) : Option Receipt → Prop
  | none => t = s
  | some r => h i j s r.memory r.request = some (r.reply,t)

theorem Account.matches (ok : Account h i j s t ev) : Matches (atState h i j s) ev := by
  rintro r rfl
  change h i j s r.memory r.request = some (r.reply,t) at ok
  rw [atState,ok]
  rfl

theorem answered (ok : answer h i j s mem req = some (reply,t,ev)) :
    Account h i j s t ev ∧
    ∀ lib, Matches lib ev → respond lib mem req = some reply := by
  rw [answer] at ok
  obtain ⟨op,kind,got⟩ := Option.bind_eq_some_iff.mp ok
  cases op with
  | external x =>
    obtain ⟨⟨r,u⟩,run,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    refine ⟨run,?_⟩
    intro lib same
    rw [respond,kind]
    exact same ⟨mem,req,reply⟩ rfl
  | _ =>
    obtain ⟨n,result,eq⟩ := Option.bind_eq_some_iff.mp got
    cases eq
    refine ⟨rfl,?_⟩
    intro lib _
    simp only [respond,kind,Option.bind_eq_bind,Option.bind_some,result,Option.map_some]
theorem invoked (ok : invoke h i j s mem inv = some (out,t,ev)) :
    Account h i j s t ev ∧
    ∀ lib, Matches lib ev → ∃ v,
      HayateRustUllbcCall.invoke lib mem inv = some (v,out) := by
  rw [invoke] at ok
  obtain ⟨⟨rq,pre⟩,args,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨r,u,event⟩,sent,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨v,valid,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨changed,done,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨after,stored,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  obtain ⟨run,used⟩ := answered sent
  refine ⟨run,?_⟩
  intro lib same
  exact ⟨v,by
    simp only [HayateRustUllbcCall.invoke,args,used lib same,valid,done,stored,
      Option.bind_eq_bind,Option.bind_some,pure]⟩

theorem called (ok : call h i j s mem term = some (out,t,ev)) :
    Account h i j s t ev ∧ ∀ lib, Matches lib ev →
      HayateRustUllbcBlock.call lib mem term = some out := by
  cases term with
  | call inv next unwind =>
    obtain ⟨run,used⟩ := invoked (inv := inv) ok
    refine ⟨run,?_⟩
    intro lib same
    obtain ⟨v,eq⟩ := used lib same
    rw [HayateRustUllbcBlock.call,eq]
    rfl
  | _ =>
    cases ok
    exact ⟨rfl,fun _ _ => rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReceipt

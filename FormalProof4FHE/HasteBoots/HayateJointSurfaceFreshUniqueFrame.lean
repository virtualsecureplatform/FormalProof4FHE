module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshUniqueRoute

@[expose] public section
/-! Identify both observations of a verifier invocation even under different fuel and depth bounds. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustAccepted (Surface)
open HayateRustRoles (singleGate)
open HayateRustCalls (Call)
open HayateRustSource (count)
noncomputable section
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000
namespace MachineCode.Blocks.Fresh
open Parents (Before)
open Loop (overwrite producer signal unequal same_value)
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterRef
open Loop.Wiring (Wired taken keyState keyFixed keyBody)
open Loop.Wiring.Prelude (Transition Walk Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Scratch (Hop Protected safeAt plainStep)
variable {α S : Type} {i j k l d n t u fn slot src dst : Nat}
    {lib : Imports S} {mem origin after m₀ m₁ m₂ m₃ : Heap}
    {xs rows digits : List Datum} {ptr : Addr} {api : Surface} {packet : Datum}
    {radix : Radix} {other : Other} {keep pcs : List Nat}
    {pick : Decode α S} {entry : Input α S} {solo : Bool}
open Erasure (State written)
open HayateRustUllbcStore (replace)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcHashState (encode)
open HayateRustTokens (Token)
open Wire (Bytes)
open Loop.Wiring.Prelude (okValue)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {test : Heap → Prop} {compute : PairMethod} {label : Bytes}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
open Loop.Wiring.Prelude (ReadOnly)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
variable {pp : Addr} {q : Datum}
open Loop (Incoming uniqueFrom)
variable {ps : List (Passage S)} {p p' e : Passage S} {back : Incoming} {ev : Receipt}
    {a : Call α} {id tag : Nat}
open NativeRootMessage (Digest)
open Parents (Locals readPart ambient)
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
theorem role_arrival (origin : KeyOrigin lib entry packet total)
    (seen : Reach lib pick entry k x mem xs ans y a) (member : k ∈ roleChain) :
    (roleParent entry.api k = none ∧ x = entry.start ∧
      mem = Port.initial entry.api entry.gates entry.heap ∧
      xs = Port.forwarded entry.api entry.gates ∧ ans = Port.success ∧
      y = entry.stop ∧ a = entry.call) ∨
    ∃ i fuel depth x₀ m args post ans₀ y₀ a₀ path p ev,
      VisitedFrame lib pick entry fuel depth i x₀ m args post ans₀ y₀ a₀ path ∧
      p ∈ path ∧ roleParent entry.api k = some (i,p.number) ∧
      p.event = some ev ∧ x = p.start ∧ mem = ev.taken ∧ xs = ev.request.values ∧
        ans = ev.answer ∧ y = p.stop ∧ a = pick i a₀ p := by
  cases seen with
  | first => exact .inl ⟨role_root _,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | child root frame ok path hit called link event =>
    obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp hit
    have valid := (Loop.at_tail path eq).1
    exact .inr ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,⟨root,frame,ok,path⟩,hit,
      role_parent_of_call origin root frame valid called link member,event,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem role_invocation_unique (origin : KeyOrigin lib entry packet total)
    (one : Reach lib pick entry k x mem xs ans y a) (member : k ∈ roleChain)
    (two : Reach lib pick entry k x₁ m ys ans₁ y₁ a₁) :
    x = x₁ ∧ mem = m ∧ xs = ys ∧ ans = ans₁ ∧ y = y₁ ∧ a = a₁ := by
  induction one generalizing x₁ m ys ans₁ y₁ a₁ with
  | first =>
    rcases role_arrival origin two member with start | child
    · obtain ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩ := start
      exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,route,_⟩ := child
    rw [role_root] at route
    contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev root frame _ path hit
      called link event ih =>
    obtain ⟨pre,tail,eq⟩ := List.mem_iff_append.mp hit
    have valid := (Loop.at_tail path eq).1
    have site := role_parent_of_call origin root frame valid called link member
    obtain ⟨chain,once⟩ := role_parent_site member site
    rcases role_arrival origin two member with start | child
    · rw [start.1] at site
      contradiction
    obtain ⟨j,_,_,_,_,_,_,_,_,_,other,e,r,visit,seen,route,receipt,rfl,rfl,rfl,rfl,rfl,rfl⟩ := child
    obtain ⟨rfl,pc⟩ := Prod.mk.inj (Option.some.inj (site.symm.trans route))
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := ih chain visit.1
    have same := (path_unique path visit.2.2.2).2.2
    subst other
    cases unique_occurrence once frame.top path ⟨hit,rfl⟩ ⟨seen,pc.symm⟩
    cases Option.some.inj (event.symm.trans receipt)
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem role_path_unique (origin : KeyOrigin lib entry packet total)
    (one : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (two : VisitedFrame lib pick entry fuel₁ depth₁ i x₁ m ys post₁ ans₁ y₁ a₁ qs)
    (member : i ∈ roleChain) : ps = qs := by
  obtain ⟨rfl,rfl,rfl,_,_,_⟩ := role_invocation_unique origin one.1 member two.1
  exact (path_unique one.2.2.2 two.2.2.2).2.2

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

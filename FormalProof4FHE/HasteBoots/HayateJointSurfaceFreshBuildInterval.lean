module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildInstall

@[expose] public section
/-! Carry invariants from a specific predecessor passage on the recorded execution path. -/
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
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
theorem Occurs.interval
    (seen : Occurs ps dst p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) origin x ps)
    (cert : tracedInterval i src dst pcs = true) (top : i < count)
    (start : inInterval pcs dst 0 = false)
    (initial : ∀ r, Occurs ps src r → P r.after)
    (step : ∀ n m m', n ∈ pcs → Before lib i n origin m →
      Transition lib i n m m' → P m → P m') : P p.mem := by
  have stop₀ : inInterval pcs dst p.number = true := by simp [inInterval,seen.pc]
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp seen.member
  clear seen
  induction init using List.reverseRecOn generalizing p tail with
  | nil =>
    subst ps
    have pos := Option.some.inj (Loop.begins run).1
    rw [←pos,start] at stop₀
    contradiction
  | append_singleton pre q ih =>
    rw [List.append_assoc] at eq
    obtain ⟨valid,more⟩ := Loop.at_tail (pre := pre) run eq
    obtain ⟨next,heap,_⟩ := Loop.begins more
    have member := List.mem_iff_append.mpr (show ∃ a b, ps = a ++ q :: b from ⟨pre,p::tail,eq⟩)
    have here : Occurs ps q.number q := ⟨member,rfl⟩
    have num := (MachineCode.number valid.hit).symm.trans valid.aligned.number
    have ok := List.all_eq_true.mp cert q.code (List.mem_of_find?_eq_some valid.project)
    rw [←num,Bool.or_eq_true,beq_iff_eq] at ok
    rw [←heap]
    rcases ok with same | test
    · exact initial q ⟨member,same⟩
    have move := Loop.outgoing_step valid top (by rw [next];simp)
    rw [next] at move
    have older := List.all_eq_true.mp test _ move
    have yes : q.number ∈ pcs := by simpa [nextPC,intervalEdge,stop₀] using older
    have earlier : inInterval pcs dst q.number = true := by simp [inInterval,yes]
    exact step _ _ _ yes (here.prefix_run run) (here.move run)
      (ih (p := q) (tail := p::tail) earlier eq)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

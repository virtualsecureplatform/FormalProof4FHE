module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildAccepted

@[expose] public section
/-! Identify the builder arguments after resolving Rust references to the proof and coefficient slices. -/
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
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
theorem pair_inputs (read : build.pair true mem xs = some v)
    (qslot : xs[0]? = some pts) (row₀ : xs[1]?.bind (borrowOne mem) = some input) :
    build.copy true pts input = some v := by
  unfold SwitchBuilders.pair at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Option.bind_some]
    at qslot row₀
  simp only [qslot,row₀,Option.bind_eq_bind,Option.bind_some] at read
  exact read

theorem group_inputs (read : build.group true mem xs = some v)
    (qslot : xs[2]? = some pts) (row₀ : xs[3]?.bind (readVector mem) = some input) :
    ∃ d stride, build.groups true [d,stride,pts,input] = some v := by
  unfold SwitchBuilders.group at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Option.bind_some]
    at qslot row₀
  simp only [qslot,row₀,Option.bind_eq_bind,Option.bind_some] at read
  exact ⟨_,_,read⟩

theorem batch_inputs (read : build.batch mem xs = some v)
    (head : xs[11]? = some input) (last : xs[12]? = some tail₀) :
    ∃ args out, args[11]? = some input ∧ args[12]? = some tail₀ ∧
      build.assemble args = some out ∧ v = claimResult false out := by
  unfold SwitchBuilders.batch at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at head last
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨_,_,read⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨out,run,eq⟩ := Option.bind_eq_some_iff.mp read
  exact ⟨_,out,congrArg some head,congrArg some last,run,(Option.some.inj eq).symm⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

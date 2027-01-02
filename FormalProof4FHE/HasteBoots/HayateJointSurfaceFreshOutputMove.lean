module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildRegister

@[expose] public section
/-! Recover the source operand of an executed move out of a record field. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
theorem local_take (ops : Locals i j mem after)
    (safe : Parents.apart i j lo 1 src dst = true)
    (code : (source i j).map (fun b => (b.body.drop lo).take 1) =
      some [.assign (.slot dst tag) (.use (.move place) true)]) :
    ∃ m : Heap, m (.localSlot src) = mem (.localSlot src) ∧
      HayateRustUllbcHeap.operand m (.move place) = some (after (.localSlot dst)) := by
  obtain ⟨b,found,steps⟩ := ops
  simp only [Parents.apart,found,Option.any_some,Bool.and_eq_true] at safe
  rw [found,Option.map_some,Option.some.injEq] at code
  obtain ⟨left,before,rest⟩ := splitSteps (n := lo) steps
  obtain ⟨right,at₀,tail⟩ := splitSteps (n := 1) rest
  rw [code,localSteps,MachineCode.step,evaluate] at at₀
  obtain ⟨m,act,last⟩ := Option.bind_eq_some_iff.mp at₀
  obtain ⟨⟨v,m'⟩,run,written⟩ := Option.bind_eq_some_iff.mp act
  have eq : replace m' (.localSlot dst) v = right :=
    (show replace m' (.localSlot dst) v = m from Option.some.inj written).trans
      (Option.some.inj last)
  refine ⟨left,(locals_kept before safe.1).slot_eq List.mem_cons_self,?_⟩
  rw [(locals_kept tail safe.2).slot_eq List.mem_cons_self,←eq,root_eq]
  exact HayateRustUllbcMove.original run

def outputRef := (Addr.root (.localSlot 239)).field (.adt 333 none) 0

theorem first_output_point (ops : Locals 19 249 mem after) :
    outputRef.load mem = some (after (.localSlot 308)) := by
  obtain ⟨m,eq,read⟩ := local_take (src := 239) (lo := 14) (tag := 7479) (dst := 308)
    (place := .field (.slot 239 20304) (.adt 333 none) 0 7479) ops rfl rfl
  change outputRef.load m = _ at read
  simp only [outputRef,Addr.load,eq] at read ⊢
  exact read

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

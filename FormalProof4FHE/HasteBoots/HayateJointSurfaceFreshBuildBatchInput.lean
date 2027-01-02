module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildSingle

@[expose] public section
/-! Follow the batch query move and reborrow the full submitted digit grid for key_inputs. -/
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
theorem BuildAt.batch_input (ready : BuildAt false api packet (.vector rows) mem)
    (shape : false = singleGate api.kind)
    (data : InHeaderPacket packet (digitAddr api) (.vector digits))
    (methods : BuildMethods lib build)
    (first : Transition lib 20 318 mem m₁)
    (second : Transition lib 20 322 m₁ after) :
    ∃ d stride, build.groups true [d,stride,.vector rows,.vector digits] =
      some (after (.localSlot 453)) := by
  obtain ⟨m,ev,obs⟩ := pure_step (d := 458) (fn := 165) first methods.inputRows rfl
  have points : m (.localSlot 456) = .vector rows := by
    apply obs.ops.extract (lo := 22) (len := 1) ready.points rfl
    intro m live
    rw [←overwrite live]
    rfl
  obtain ⟨ℓ,_,loaded,ref⟩ := ready.proofData
  have address : m (.localSlot 459) = .pointer (digitAddr api ℓ) none := by
    apply obs.ops.extract (lo := 27) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    cases api <;> first | rfl | contradiction
  have next := (obs.arguments [456] rfl).write (d := 458) ev.answer.value (by decide)
  have qs : m₁ (.localSlot 456) = .vector rows := by
    rw [obs.post,next.slot_eq List.mem_cons_self,points]
  have read := data ℓ ev.taken (((obs.saved [] rfl).allocations ℓ).trans loaded)
  obtain ⟨ds,h,returned⟩ := vector_argument obs.answer
    ((obs.moved 0 459 rfl).trans (congrArg some address))
  cases Datum.vector.inj (Option.some.inj (h.symm.trans read))
  obtain ⟨m',ev',obs'⟩ := pure_step (d := 453) (fn := 1094) second methods.batchInputs rfl
  have arg₃ := obs'.ops.slice (lo := 0) (dst := 457) (a := 41867) (b := 11062)
    (c := 533) (e := 41866) (obs.stored.trans returned) rfl rfl
  have preserved := obs'.ops.kept (keep := [456]) rfl
  have proof := data ℓ ev'.taken (((obs'.saved [] rfl).allocations ℓ).trans
    (((obs.kept (keep := []) rfl (by decide)).allocations ℓ).trans loaded))
  rw [obs'.stored]
  apply group_inputs obs'.answer
  · exact (obs'.moved 2 456 rfl).trans (congrArg some
      ((preserved.slot_eq List.mem_cons_self).trans qs))
  rw [obs'.moved 3 457 rfl,arg₃,Option.bind_some]
  exact read_vector proof

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOutputSingle

@[expose] public section
/-! Recover the moved query grid and the reborrowed extraction proof slice passed to key_outputs. -/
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
theorem group_outputs (read : build.group false mem xs = some v)
    (qslot : xs[2]? = some pts) (row₀ : xs[3]?.bind (readVector mem) = some input) :
    ∃ d stride, build.groups false [d,stride,pts,input] = some v := by
  unfold SwitchBuilders.group at read
  split at read <;> try contradiction
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq,Option.bind_some]
    at qslot row₀
  simp only [qslot,row₀,Option.bind_eq_bind,Option.bind_some] at read
  exact ⟨_,_,read⟩

theorem batch_end_pair (key : KeyPacket api packet mem)
    (shape : false = singleGate api.kind)
    (data : extractionData api false packet endRows)
    (methods : BuildMethods lib build)
    (first : Transition lib 20 326 mem m₁)
    (second : Transition lib 20 331 m₁ after) :
    ∃ d stride, build.groups false [d,stride,mem (.localSlot 429),.vector endRows] =
      some (after (.localSlot 461)) := by
  obtain ⟨m,ev,obs⟩ := pure_step (d := 466) (fn := 1095) first methods.extractionRows rfl
  have points := transferred_local (src := 429) (dst := 464) (tag := 7480) (lo := 16)
    obs.ops rfl rfl
  obtain ⟨ℓ,_,loaded,ref⟩ := key
  have address : m (.localSlot 467) = .pointer (batchVector api true ℓ) none := by
    apply obs.ops.extract (lo := 21) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    cases api <;> first | rfl | contradiction
  have next := (obs.arguments [464] rfl).write (d := 466) ev.answer.value (by decide)
  have qs : m₁ (.localSlot 464) = mem (.localSlot 429) := by
    rw [obs.post,next.slot_eq List.mem_cons_self,points]
  have read := data ℓ ev.taken (((obs.saved [] rfl).allocations ℓ).trans loaded)
  obtain ⟨ds,h,returned⟩ := vector_argument obs.answer
    ((obs.moved 0 467 rfl).trans (congrArg some address))
  cases Datum.vector.inj (Option.some.inj (h.symm.trans read))
  obtain ⟨m',ev',obs'⟩ := pure_step (d := 461) (fn := 1096) second methods.batchOutputs rfl
  have arg₃ := obs'.ops.slice (lo := 0) (dst := 465) (a := 41876) (b := 41873)
    (c := 533) (e := 41875) (obs.stored.trans returned) rfl rfl
  have preserved := obs'.ops.kept (keep := [464]) rfl
  have proof := data ℓ ev'.taken (((obs'.saved [] rfl).allocations ℓ).trans
    (((obs.kept (keep := []) rfl (by decide)).allocations ℓ).trans loaded))
  rw [obs'.stored]
  apply group_outputs obs'.answer
  · exact (obs'.moved 2 464 rfl).trans (congrArg some
      ((preserved.slot_eq List.mem_cons_self).trans qs))
  rw [obs'.moved 3 465 rfl,arg₃,Option.bind_some]
  exact read_vector proof

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

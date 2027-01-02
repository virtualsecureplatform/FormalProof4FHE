module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshOutputMove

@[expose] public section
/-! Read the extraction query and the exact submitted value or proof vector at assembly entry. -/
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
def extractionAddr (api : Surface) (ℓ : Nat) :=
  (batchVector api true ℓ).field (.adt 83 none) 1

def extractionData (api : Surface) (solo : Bool) (packet : Datum) (endRows : List Datum) :=
  InHeaderPacket packet (if solo then extractionAddr api else batchVector api true)
    (.vector endRows)

def TerminalRead (solo : Bool) (m : Heap) (q : Datum) :=
  if solo then outputRef.load m = some q else m (.localSlot 429) = q

theorem step_output (obs : PureStep 19 249 307 (build.pair false) mem after m ev)
    (packet₀ : KeyPacket api packet mem) (shape : true = singleGate api.kind)
    (data : extractionData api true packet endRows) :
    ∃ q, outputRef.load mem = some q ∧ build.copy false q (.vector endRows) =
      some (after (.localSlot 307)) := by
  obtain ⟨ℓ,_,loaded,ref⟩ := packet₀
  have address : m (.localSlot 309) = .pointer (extractionAddr api ℓ) none := by
    apply obs.ops.extract (lo := 17) (len := 2) ref rfl
    intro m live
    rw [←overwrite live]
    cases api <;> first | rfl | contradiction
  refine ⟨_,first_output_point obs.ops,?_⟩
  have addr := (obs.moved 1 309 rfl).trans (congrArg some address)
  have point := obs.moved 0 308 rfl
  have read : (extractionAddr api ℓ).load ev.taken = some (.vector endRows) :=
    data ℓ ev.taken (((obs.saved [] rfl).allocations ℓ).trans loaded)
  have pass := obs.answer
  unfold SwitchBuilders.pair at pass
  split at pass <;> try contradiction
  rename_i a b eq
  rw [eq] at point addr
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Option.some.injEq] at point addr
  simp only [point,addr,borrowOne,read,Option.bind_eq_bind,Option.bind_some] at pass
  rw [obs.stored]
  exact pass

theorem packet_carried (stored : KeyPacket api packet mem) (keep : SavedSlots [7] mem after) :
    KeyPacket api packet after := by
  obtain ⟨ℓ,secure,loaded,ref⟩ := stored
  exact ⟨ℓ,secure,(keep.allocations ℓ).trans loaded,(keep.slot_eq List.mem_cons_self).trans ref⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

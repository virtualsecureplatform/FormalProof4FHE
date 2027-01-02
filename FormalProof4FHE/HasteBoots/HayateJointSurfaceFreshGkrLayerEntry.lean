module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrLayerPolys

@[expose] public section
/-! Track the cubic slice and claim through the nested call frame. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
abbrev CubicRead := Sextic → List Token → List Datum → Sextic → Prop

def CheckedCubics (machine : Imports (State α T)) (k : Nat) (polys : List Datum)
    (read : CubicRead) :=
  value push (.vector polys) = .vector polys ∧
    ∀ fuel depth start mem xs post ans stop tr ptr claim,
    Frame machine fuel depth 89 start mem xs post ans stop → passed 89 post →
    CubicInput tr ptr k polys (enter 89 mem xs) →
    enter 89 mem xs (.localSlot 4) = sexticCell claim →
    ∃ ops rhos out, SameSession start stop ops ∧ ans.value = cubicResult rhos out ∧
      read claim ops rhos out

theorem sextic_cell_fixed (name : Root → Root) (x : Sextic) :
    value name (sexticCell x) = sexticCell x := by
  simp only [sexticCell,value,map_eq,List.map_cons,List.map_nil,List.map_map]
  rfl

theorem LayerState.cubic_wire
    (tx : mem (.localSlot 49) = allocated la.id) (len : mem (.localSlot 50) = .bits (la.index+1))
    (slice : mem (.localSlot 52) = endView (layerPolys la.proof) la.polys)
    (start₀ : mem (.localSlot 29) = sexticCell claim) :
    Wired 83 28 mem [allocated la.id,.bits (la.index+1),
      endView (layerPolys la.proof) la.polys,sexticCell claim] (28::layerKeep) := by
  have first : front 83 28 mem = lastFront 83 28 0 mem := rfl
  have step₀ := front_step (i := 83) (j := 28) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 51) (a := 67009) (b := 67006) (c := 533) (e := 67008) slice)
  have eq := first.trans step₀
  constructor <;> rw [taken,eq,←overwrite tx,←overwrite len,←overwrite start₀]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem LayerInput.cubic_entry
    (args : LayerInput la mem)
    (request : xs = [allocated la.id,.bits (la.index+1),
      endView (layerPolys la.proof) la.polys,sexticCell claim])
    (fixed : value push (.vector la.polys) = .vector la.polys)
    (size : xs.length = (sourceBody 89).arity) :
    CubicInput (.root (.allocation (2*la.id+1))) (migrate push (layerPolys la.proof))
      (la.index+1) la.polys (enter 89 mem xs) ∧
      enter 89 mem xs (.localSlot 4) = sexticCell claim := by
  refine ⟨⟨?_,?_,?_,args.polys_read.enter fixed _ _⟩,?_⟩
  · exact MachineCode.arg (k := 0) (v := allocated la.id) size (by rw [request]; rfl)
  · exact MachineCode.arg (k := 1) (v := .bits (la.index+1)) size (by rw [request]; rfl)
  · exact MachineCode.arg (k := 2) (v := endView (layerPolys la.proof) la.polys)
      size (by rw [request]; rfl)
  rw [MachineCode.arg (k := 3) (v := sexticCell claim) size (by rw [request]; rfl),
    sextic_cell_fixed]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

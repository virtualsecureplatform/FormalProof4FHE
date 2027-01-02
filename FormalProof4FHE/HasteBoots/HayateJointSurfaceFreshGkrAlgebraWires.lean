module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraViews

@[expose] public section
/-! Identify the arguments and retained cells at the three GKR calls. -/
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
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
def algebraProducts (g : AlgebraArgs) : List Datum :=
  [localPointer 122,endView algebraRequests g.rows,endView (lookupField g.proof 0) g.mults,
    endView (lookupField g.proof 1) g.top]

def algebraSeed (g : AlgebraArgs) : List Datum :=
  [localPointer 122,endView (lookupField g.proof 1) g.top]

def initialTree (pts cur : List Datum) := Datum.tuple [.vector pts,.vector cur]

def algebraLayers (g : AlgebraArgs) (pts cur : List Datum) : List Datum :=
  [localPointer 122,endView (lookupField g.proof 2) g.layers,initialTree pts cur,unmasked]

theorem algebra_top_wire (ver : Entry)
    (tx : mem (.localSlot 132) = localPointer 122)
    (reqs : mem (.localSlot 134) = endView algebraRequests g.rows)
    (cnt : mem (.localSlot 135) = endView (lookupField g.proof 0) g.mults)
    (top₀ : mem (.localSlot 140) = endView (lookupField g.proof 1) g.top) :
    Wired (algebraFor ver) 94 mem (algebraProducts g) algebraKeep := by
  have first : front 23 94 mem = lastFront 23 94 0 mem := rfl
  have step₀ := front_step (i := 23) (j := 94) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 139) (a := 46912) (b := 31297) (c := 533) (e := 46911) top₀)
  have eq := first.trans step₀
  suffices Wired 23 94 mem (algebraProducts g) algebraKeep by
    cases ver <;> exact ⟨this.args_eq,this.saved⟩
  constructor <;> rw [taken,eq,←overwrite tx,←overwrite reqs,←overwrite cnt]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem algebra_seed_wire (ver : Entry)
    (tx : mem (.localSlot 149) = localPointer 122)
    (top₀ : mem (.localSlot 152) = endView (lookupField g.proof 1) g.top) :
    Wired (algebraFor ver) 104 mem (algebraSeed g) (128::algebraKeep) := by
  have first : front 23 104 mem = lastFront 23 104 0 mem := rfl
  have step₀ := front_step (i := 23) (j := 104) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 151) (a := 46927) (b := 31297) (c := 533) (e := 46926) top₀)
  have eq := first.trans step₀
  suffices Wired 23 104 mem (algebraSeed g) (128::algebraKeep) by
    cases ver <;> exact ⟨this.args_eq,this.saved⟩
  constructor <;> rw [taken,eq,←overwrite tx]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

theorem algebra_layers_wire (ver : Entry)
    (tx : mem (.localSlot 200) = localPointer 122)
    (view : mem (.localSlot 203) = endView (lookupField g.proof 2) g.layers)
    (init : mem (.localSlot 148) = initialTree pts cur) :
    Wired (algebraFor ver) 114 mem (algebraLayers g pts cur) (128::algebraKeep) := by
  have first : front 23 114 mem = lastFront 23 114 0 mem := rfl
  have step₀ := front_step (i := 23) (j := 114) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 202) (a := 47026) (b := 46997) (c := 533) (e := 47025) view)
  have eq := first.trans step₀
  suffices Wired 23 114 mem (algebraLayers g pts cur) (128::algebraKeep) by
    cases ver <;> exact ⟨this.args_eq,this.saved⟩
  constructor <;> rw [taken,eq,←overwrite tx,←overwrite init]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraWires

@[expose] public section
/-! Separate the local child transcript from proof fields and canonical requests on entry. -/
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
theorem push_local_separate (out : OuterRef ptr) (d : Nat) :
    base (migrate push ptr) ≠ some (.allocation (2*d)) := by
  induction ptr with
  | root r =>
    cases r with
    | localSlot d => exact (out d rfl).elim
    | global d => nofun
    | allocation n =>
      change some (Root.allocation (2*n+1)) ≠ some (.allocation (2*d))
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
  | staticText => nofun
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih out

def algebraTopArgs (g : AlgebraArgs) : TopArgs :=
  ⟨244,migrate push algebraRequests,migrate push (lookupField g.proof 0),
    migrate push (lookupField g.proof 1),g.rows,g.mults,g.top⟩

structure AlgebraFixed (g : AlgebraArgs) : Prop where
  rows : value push (.vector g.rows) = .vector g.rows
  counts : value push (.vector g.mults) = .vector g.mults
  evals : value push (.vector g.top) = .vector g.top
  layers : value push (.vector g.layers) = .vector g.layers

theorem AlgebraReady.top_entry (st : AlgebraReady g mem) (fixed : AlgebraFixed g)
    (sent : xs = algebraProducts g) (size : xs.length = (sourceBody 68).arity) :
    TopInput (algebraTopArgs g) (enter 68 mem xs) := by
  refine ⟨?_,?_,?_,?_,⟨outer_enter (ptr := algebraRequests) (factor_load st.rows) fixed.rows _ _,
    by nofun⟩,⟨st.counts.enter fixed.counts _ _,push_local_separate st.counts.outer 122⟩,
    ⟨st.evals.enter fixed.evals _ _,push_local_separate st.evals.outer 122⟩⟩
  · exact MachineCode.arg (k := 0) (v := localPointer 122) size (by rw [sent]; rfl)
  · exact MachineCode.arg (k := 1) (v := endView algebraRequests g.rows) size (by rw [sent]; rfl)
  · exact MachineCode.arg (k := 2) (v := endView (lookupField g.proof 0) g.mults)
      size (by rw [sent]; rfl)
  · exact MachineCode.arg (k := 3) (v := endView (lookupField g.proof 1) g.top)
      size (by rw [sent]; rfl)

def algebraEvals (g : AlgebraArgs) := migrate push (lookupField g.proof 1)
def algebraProofs (g : AlgebraArgs) := migrate push (lookupField g.proof 2)

theorem AlgebraReady.seed_entry (st : AlgebraReady g mem) (fixed : AlgebraFixed g)
    (sent : xs = algebraSeed g) (size : xs.length = (sourceBody 69).arity) :
    enter 69 mem xs (.localSlot 1) = allocated 244 ∧
    enter 69 mem xs (.localSlot 2) = endView (algebraEvals g) g.top ∧
    OuterRead (algebraEvals g) (.vector g.top) (enter 69 mem xs) :=
  ⟨MachineCode.arg (k := 0) (v := localPointer 122) size (by rw [sent]; rfl),
    MachineCode.arg (k := 1) (v := endView (lookupField g.proof 1) g.top)
      size (by rw [sent]; rfl),st.evals.enter fixed.evals _ _⟩

theorem AlgebraReady.layers_entry (st : AlgebraReady g mem) (fixed : AlgebraFixed g)
    (sent : xs = algebraLayers g pts cur) (size : xs.length = (sourceBody 70).arity)
    (stable : value push (initialTree pts cur) = initialTree pts cur) :
    LayersInput 244 (algebraProofs g) g.layers (enter 70 mem xs) ∧
    enter 70 mem xs (.localSlot 3) = initialTree pts cur := by
  refine ⟨⟨?_,?_,?_,⟨st.layers.enter fixed.layers _ _,push_local_separate st.layers.outer 122⟩⟩,?_⟩
  · exact MachineCode.arg (k := 0) (v := localPointer 122) size (by rw [sent]; rfl)
  · exact MachineCode.arg (k := 1) (v := endView (lookupField g.proof 2) g.layers)
      size (by rw [sent]; rfl)
  · exact MachineCode.arg (k := 3) (v := unmasked) size (by rw [sent]; rfl)
  rw [MachineCode.arg (k := 2) (v := initialTree pts cur) size (by rw [sent]; rfl),stable]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

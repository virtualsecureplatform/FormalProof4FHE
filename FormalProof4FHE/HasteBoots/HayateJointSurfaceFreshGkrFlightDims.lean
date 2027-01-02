module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrTryEdge

@[expose] public section
/-! Unpack the preflight tuple and keep it live until the proof checks -/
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
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
open Parents (Nested Sends)
variable {ℓ tx : Nat} {b : Bool}
variable {inside : Heap}
variable {total : List Datum → List Datum → Nat → Option Bool}


def preflightTuple (n j : Nat) := Datum.tuple [.bits n,.bits 8,.bits j]
def preflightResult (n j : Nat) := okValue 761 (preflightTuple n j)
def preflightFlow (n j : Nat) := okValue 760 (preflightTuple n j)

structure FlightDims (n j : Nat) (m : Heap) : Prop where
  size : m (.localSlot 74) = .bits n
  lanes : m (.localSlot 75) = .bits 8
  jobs : m (.localSlot 76) = .bits j

theorem flight_extract (path₀ : Walk lib (algebraFor ver) [31,33,36] mem after)
    (ret : mem (.localSlot 79) = preflightResult n j) : FlightDims n j after := by
  obtain ⟨mid,a,rest⟩ := path₀.uncons
  obtain ⟨last,b,c⟩ := rest.uncons
  have first : mid (.localSlot 78) = preflightFlow n j := by
    apply fixed_step (test := fun m => m (.localSlot 78) = preflightFlow n j) a
    intro _ _ _
    rw [←overwrite ret]
    cases ver <;> exact ⟨_,_,rfl,rfl⟩
  have second : last (.localSlot 78) = preflightFlow n j := by
    apply fixed_step (test := fun m => m (.localSlot 78) = preflightFlow n j) b
    intro _ _ _
    rw [←overwrite first]
    cases ver <;> exact ⟨_,_,rfl,rfl⟩
  apply fixed_step (test := FlightDims n j) c.single
  intro _ _ _
  rw [←overwrite second]
  cases ver <;> exact ⟨_,_,rfl,rfl,rfl,rfl⟩

theorem FlightDims.next (dims : FlightDims n j mem) (safe : RowStorage lib)
    (st : AlgebraEntry g ℓ tx mem)
    (trn : Transition lib (algebraFor ver) k mem after) (whereAt : k = 40 ∨ k = 45) :
    FlightDims n j after := by
  have site : k ∈ rowPrior (algebraFor ver) := by
    rcases whereAt with rfl | rfl <;> cases ver <;> decide
  have check := safe.protects (keep := [6,74,75,76]) site (by cases ver <;> decide)
  have key : rowSlot (algebraFor ver) = 6 := by cases ver <;> rfl
  rw [key] at check
  have live := (st.live ver).proof
  rw [key] at live
  have held := row_transition trn (by decide) live check safe.clean
    (no_row_loans (by rcases whereAt with rfl | rfl <;> cases ver <;> rfl))
    (by rcases whereAt with rfl | rfl <;> cases ver <;> rfl)
  exact ⟨(held.slot_eq (by decide)).trans dims.size,(held.slot_eq (by decide)).trans dims.lanes,
    (held.slot_eq (by decide)).trans dims.jobs⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrFlightDims

@[expose] public section
/-! Recover the successful nested preflight before the algebra size checks -/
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


def preflightFor : Entry → Nat
  | .direct16 => 66
  | _ => 76

def FlightReturned (lib : Imports S) (ver : Entry) (origin : Heap) (n j : Nat) :=
  ∀ m after x y ev inner, Before lib (algebraFor ver) 29 origin m →
    InnerCall lib (algebraFor ver) 29 (preflightFor ver) 79 m after x y ev inner →
    passed (preflightFor ver) inner → inner (.localSlot 0) = preflightResult n j

theorem flight_returned
    (profile : FlightReturned lib ver origin n j)
    (b49 : Before lib (algebraFor ver) 49 origin mem)
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib) :
    FlightDims n j mem := by
  have cert := (algebra_edges ver).1
  have top := algebra_bound ver
  obtain ⟨m45,b45,e45⟩ := step_back (j := 45) b49 cert top (by decide) rfl
  obtain ⟨m40,b40,e40⟩ := step_back (j := 40) b45 cert top (by decide) rfl
  obtain ⟨m36,b36,e36⟩ := step_back (j := 36) b40 cert top (by decide) rfl
  obtain ⟨m33,b33,e33⟩ := step_back (j := 33) b36 cert top (by decide) rfl
  obtain ⟨m31,b31,e31⟩ := step_back (j := 31) b33 cert top (by decide) rfl
  obtain ⟨m29,b29,e29⟩ := step_back (j := 29) b31 cert top (by decide) rfl
  obtain ⟨_,_,event,_,call⟩ := transition_inner (k := preflightFor ver) (d := 79)
    e29.transition (by cases ver <;> rfl)
  have pass := call.passed_body (preflight_tag e31.transition ⟨e33⟩)
  obtain ⟨_,_,frame⟩ := call.frame
  have stored := HayateRustUllbcBranchReads.present (reply_iff.mp frame.returned).1
  have ret : m31 (.localSlot 79) = preflightResult n j := by
    rw [call.stored,←HayateRustUllbcRelocate.back event.answer.value,←stored,profile _ _ _ _ _ _ b29 call pass]
    rfl
  have out := flight_extract (ver := ver) (mem := m31) (after := m40)
    (.cons e31.transition (.cons e33.transition (.cons e36.transition (.nil _)))) ret
  have now := out.next safe (st.held (st.prefix safe b40 (.inl (by cases ver <;> decide)))
    (by decide)) e40.transition (.inl rfl)
  exact now.next safe (st.held (st.prefix safe b45 (.inl (by cases ver <;> decide)))
    (by decide)) e45.transition (.inr rfl)

structure AlgebraSetup (lib : Imports S) (ver : Entry) (origin : Heap)
    (g : AlgebraArgs) (n j d : Nat) : Prop where
  small : n < 64
  count : j < 2^64
  sources : ∃ ptr, origin (.localSlot 3) = .pointer ptr (some d)
  rows : ∀ m, Before lib (algebraFor ver) 22 origin m → m (.localSlot 8) = .vector g.rows
  profile : FlightReturned lib ver origin n j

theorem AlgebraSetup.sized
    (prep : AlgebraSetup lib ver origin g n j d)
    (st : AlgebraEntry g ℓ tx origin) (safe : RowStorage lib)
    (calls : SizeChecks lib (algebraFor ver) total)
    (b49 : Before lib (algebraFor ver) 49 origin mem) :
    AlgebraSize g n j d mem := by
  have kept := st.prefix safe b49 (.inl (by cases ver <;> decide))
  have data := st.requests safe calls.rows prep.rows b49 (.inl (by decide))
  have dims := flight_returned prep.profile b49 st safe
  obtain ⟨p,slots₀⟩ := prep.sources
  exact ⟨(st.held kept (by decide)).ready data.rows data.view,dims.size,⟨dims.jobs,prep.count⟩,
    ⟨p,(kept.slot_eq (by decide)).trans slots₀⟩,prep.small,dims.lanes⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

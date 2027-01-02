module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrJobHandoff

@[expose] public section
/-! Move both virtual request vectors into the reached lookup frame without changing their contents -/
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

variable {canon : List Datum → Option (List Datum)} {pack : Addr} {req : Request}
variable {make : JobBuilder} {js : JobSite} {reqs forms : List Datum}

def StableJobs (make : JobBuilder) :=
  ∀ b n rs fs, make b n = some (rs,fs) →
    value push (.vector rs) = .vector rs ∧ value push (.vector fs) = .vector fs

theorem JobData.fixed (data : JobData make b reqs forms) (ok : StableJobs make) :
    value push (.vector reqs) = .vector reqs ∧ value push (.vector forms) = .vector forms := by
  obtain ⟨_,run⟩ := data.generated
  exact ok _ _ _ _ run

structure JobInputs (make : JobBuilder) (b : Bool) (slot : Nat) (m : Heap) : Prop where
  vectors : ∃ rs fs, JobData make b rs fs ∧ FullRequests slot rs m ∧ FullRequests (slot+1) fs m

theorem JobMethods.delivered_at
    (calls : JobMethods lib make js) (ok : StableJobs make)
    (nested : Nested lib js.outer js.handoff js.inner origin after) :
    JobInputs make js.main js.rowSlot after ∧
      ∃ n, after (.localSlot (js.rowSlot+1)) =
        .pointer (.root (.allocation (2*js.linear))) (some n) := by
  obtain ⟨m,prior,sent⟩ := nested
  obtain ⟨rs,fs,built,vals,rsPtr,fsPtr⟩ := calls.tables prior
  obtain ⟨same₀,same₁⟩ := built.fixed ok
  obtain ⟨mid,raw,args,ops,live,rfl,put⟩ := sent.unpack (keep := js.jobSlots)
    (by cases js <;> rfl)
  have first := ((ops.kept (keep := [js.rowPtr-1]) (by cases js <;> rfl)).slot_eq
    List.mem_cons_self).trans rsPtr
  have second : mid (.localSlot (js.linearPtr-1)) = localView js.linear fs := by
    cases js
    · exact ops.slice (lo := 0) (a := 19656) (b := 19653) (c := 533) (e := 19655) fsPtr rfl rfl
    · exact ops.slice (lo := 0) (a := 19655) (b := 19653) (c := 533) (e := 19654) fsPtr rfl rfl
    · exact ops.slice (lo := 0) (a := 22408) (b := 19653) (c := 533) (e := 22407) fsPtr rfl rfl
    · exact ops.slice (lo := 0) (a := 22406) (b := 19653) (c := 533) (e := 55189) fsPtr rfl rfl
  have stored := vals.saved live
  have first₀ := (put (js.rowSlot-1) (js.rowPtr-1) (by cases js <;> rfl)).trans
    (congrArg (value push) first)
  rw [show js.rowSlot - 1 + 1 = js.rowSlot by cases js <;> rfl] at first₀
  have linear₀ := (put js.rowSlot (js.linearPtr-1) (by cases js <;> rfl)).trans
    (congrArg (value push) second)
  refine ⟨?_,fs.length,linear₀⟩
  refine ⟨rs,fs,built,⟨_,first₀,outer_enter (factor_load stored.rows) same₀ _ _⟩,?_⟩
  exact ⟨_,linear₀,outer_enter (factor_load stored.forms) same₁ _ _⟩

theorem JobMethods.delivered
    (calls : JobMethods lib make js) (ok : StableJobs make)
    (nested : Nested lib js.outer js.handoff js.inner origin after) :
    JobInputs make js.main js.rowSlot after := by
  exact (calls.delivered_at ok nested).1

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

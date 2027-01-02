module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsInit

@[expose] public section
/-! Post the request number and show the same cursor is used in both call arguments. -/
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
variable {pw table : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
theorem TopState.emit
    (st : TopState ta idx seen mem)
    (calls : TopMethods machine)
    (ran : Resumes machine 68 post stop (some 10) mem start) :
    ∃ mid m, SameSession start mid [.append requestLabel (HayatePayload.ordinal idx)] ∧
      TopState ta idx seen m ∧ Resumes machine 68 post stop (some 13) m mid := by
  have wire : Wired 68 10 mem [allocated ta.id,labelArg 48 requestLabel,localPointer 8] topKeep := by
    rw [←overwrite st.tx]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have name : (Addr.root (.localSlot 48)).load (taken 68 10 mem) =
      some (.array (encode requestLabel)) := by rw [←overwrite st.tx];rfl
  have data : (Addr.root (.localSlot 8)).load (taken 68 10 mem) = some (.bits idx) := by
    rw [Addr.load,(wire.saved.slot_eq (by decide)).trans st.current];rfl
  obtain ⟨_,bytes,read,same,rest⟩ :=
    ran.append_read (d := 13) (fn := 1975) (pc := some 13) calls.postIndex
      (by decide +kernel) (fun _ => rfl) wire
  rw [postRequest,labelArg,localPointer,borrowed_bytes name data] at read
  have eq : HayatePayload.ordinal idx = bytes := Option.some.inj read
  subst bytes
  exact ⟨_,_,same,st.kept (wire.saved.write (d := 13) (.tuple []) (by decide)),rest⟩

theorem TopState.position
    (st : TopState ta idx seen mem)
    (ran : Resumes lib 68 post y (some 13) mem x) :
    ∃ m, TopState ta idx seen m ∧ m (.localSlot 23) = allocated ta.id ∧
      m (.localSlot 24) = .bits idx ∧ m (.localSlot 27) = .bits idx ∧
      Resumes lib 68 post y (some 14) m x := by
  obtain ⟨m,ops,rest⟩ := ran.bounds (d := 29) (k := 14) ⟨_,_,_,rfl⟩
  have tx : m (.localSlot 23) = allocated ta.id :=
    ops.extract (lo := 10) (len := 1) st.tx (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  have num : m (.localSlot 24) = .bits idx :=
    ops.extract (lo := 12) (len := 1) st.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  have pos : m (.localSlot 27) = .bits idx :=
    ops.extract (lo := 16) (len := 1) st.current (by decide +kernel)
      (by intro _ h; rw [←overwrite h]; rfl)
  exact ⟨_,st.kept ((ops.kept (by decide +kernel)).write (d := 29) .vacant (by decide)),
    tx,num,pos,rest⟩

def requestPointer (ta : TopArgs) (idx : Nat) :=
  (sliceEntry ta.requests ta.rows idx).field (.adt 310 none) 0

def countsPointer (ta : TopArgs) (idx : Nat) := sliceEntry ta.counts ta.mults idx

def configLoan :=
  HayateRustUllbc.Step.assign (.slot 26 57626)
    (.ref .shared (.field (.index (.deref (.slot 2 57610) 19642) (.copy 27 533) 19499)
      (.adt 310 none) 0 28406) (.lit .unit 603))

theorem config_loan
    (ref : mem (.localSlot 2) = endView ta.requests ta.rows) (pos : mem (.localSlot 27) = .bits idx) :
    step mem configLoan = some (replace mem (.localSlot 26) (.pointer (requestPointer ta idx) none)) := by
  have addr : HayateRustUllbcHeap.address mem
      (.field (.index (.deref (.slot 2 57610) 19642) (.copy 27 533) 19499) (.adt 310 none) 0 28406) =
      some (requestPointer ta idx) := by
    rw [HayateRustUllbcHeap.address,slice_entry_address ref pos]
    rfl
  simp only [configLoan,MachineCode.step,MachineCode.evaluate,HayateRustUllbcRvalue.borrow,
    addr,Option.bind_eq_bind,Option.bind_some]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

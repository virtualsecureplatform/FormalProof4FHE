module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatIndex

@[expose] public section
/-! Verify that the product is formed from the two array elements in the selected top row. -/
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
def pairCell (lhs rhs : Sextic) := Datum.array [sexticCell lhs,sexticCell rhs]

theorem RepeatState.multiply
    (st : RepeatState ra idx seen mem)
    (pos : mem (.localSlot 24) = .bits seen.length)
    (row : ra.top[seen.length]? = some (pairCell lhs rhs))
    (calls : RepeatMethods machine rep layer cub)
    (ran : Resumes machine 82 post stop (some 15) mem start) :
    ∃ mid m v, SameSession start mid [] ∧ SavedSlots repeatLate mem m ∧
      layer.multiply (sexticCell lhs) (sexticCell rhs) = some v ∧ m (.localSlot 30) = sexticCell v ∧
      Resumes machine 82 post stop (some 17) m mid := by
  obtain ⟨_,locals⟩ := ran.locals
  obtain ⟨m,keep,eq,_⟩ := front_suffix (off := 2) (keep := 24::repeatLate) locals (by decide +kernel)
  have ref := (keep.slot_eq (by decide)).trans st.top
  have atIndex := (keep.slot_eq (by decide)).trans pos
  have left : step m (pairLoad 22 0) = some (replace m (.localSlot 22) (sexticCell lhs)) := by
    rw [top_projection ref atIndex (st.evals.saved keep).read,row];rfl
  have first := front_step (i := 82) (j := 15) (off := 2)
    (by intro b hit; cases hit; rfl) left
  let m₀ := replace (replace m (.localSlot 22) (sexticCell lhs)) (.localSlot 23) .vacant
  have held : SavedSlots (24::repeatLate) mem m₀ :=
    (keep.write (d := 22) (sexticCell lhs) (by decide)).write _ (by decide)
  have start₀ : front 82 15 mem = lastFront 82 15 4 m₀ := eq.trans first
  have right : step m₀ (pairLoad 23 1) = some (replace m₀ (.localSlot 23) (sexticCell rhs)) := by
    rw [top_projection ((held.slot_eq (by decide)).trans st.top)
      ((held.slot_eq (by decide)).trans pos) (st.evals.saved held).read,row]
    rfl
  have second := front_step (i := 82) (j := 15) (off := 4)
    (by intro b hit; cases hit; rfl) right
  have wire : Wired 82 15 mem [sexticCell lhs,sexticCell rhs] repeatLate := by
    constructor <;> rw [taken,start₀,second]
    · rfl
    exact (held.thin (by decide)).trans ⟨fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,_,_,live,read,same,_,rest⟩ :=
    ran.read (d := 30) (fn := 234) (pc := some 17) calls.multiply (by decide +kernel)
      (fun _ => rfl) wire
  rw [LayerOperations.mul] at read
  obtain ⟨v,mul,h⟩ := Option.bind_eq_some_iff.mp read
  cases h
  exact ⟨_,_,_,same,live.write _ (by decide),mul,root_eq ..,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

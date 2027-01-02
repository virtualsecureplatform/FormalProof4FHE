module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRepeatProduct

@[expose] public section
/-! Exclude the repeated-product error return and recover the final equality comparison. -/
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
def repeatCleanup := [24,26,28]

theorem repeat_cleanup : cleanupCode 82 repeatCleanup = true := by decide +kernel

theorem repeat_mismatch (clean : lib.cleanup = Parents.discard)
    (ran : Resumes lib 82 post y (some 22) mem x) (ok : passed 82 post) : False := by
  obtain ⟨m,ops,tail⟩ :=
    ran.discard_slot (d := 13) (k := 24) (ty := 1472) (dropId := 1043) (unwind := 13) clean rfl
  have failed : tagOrBits (m (.localSlot 0)) = some 1 := by
    obtain ⟨_,hit,run⟩ := ops
    cases hit
    cases run
    rfl
  obtain ⟨_,_,_,run⟩ := tail
  exact no_failed_cleanup run clean (by decide) ok rfl repeat_cleanup (by decide +kernel) failed

theorem repeat_compare
    (ref : mem (.localSlot 29) = localPointer 30)
    (left₀ : mem (.localSlot 30) = sexticCell expected)
    (right₀ : mem (.localSlot 34) = sexticCell out)
    (calls : RepeatMethods machine rep layer cub) (clean : machine.cleanup = Parents.discard)
    (ran : Resumes machine 82 post stop (some 20) mem start) (ok : passed 82 post) :
    ∃ mid m, SameSession start mid [] ∧ SavedSlots repeatLate mem m ∧
      cub.different (sexticCell expected) (sexticCell out) = some false ∧
      Resumes machine 82 post stop (some 23) m mid := by
  have wire : Wired 82 20 mem [localPointer 30,localPointer 34] (34::repeatPair) := by
    rw [←overwrite ref]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨_,m,v,live,read,same,_,rest⟩ :=
    ran.read (d := 28) (fn := 921) (pc := some 21) calls.check (by decide +kernel)
      (fun _ => rfl) wire
  have left := (live.slot_eq (by decide)).trans left₀
  have right := (live.slot_eq (by decide)).trans right₀
  simp only [CubicOperations.compare,localPointer,borrowOne,Addr.load,left,right,sexticCell,
    Datum.present,Option.bind_eq_bind,Option.bind_some] at read
  obtain ⟨bit,diff,ret⟩ := Option.bind_eq_some_iff.mp read
  cases ret
  cases bit
  · obtain ⟨_,kept,tail⟩ := rest.local_step (pc := some 23)
      (test := SavedSlots repeatLate m) (by
        intro _ _
        exact ⟨_,rfl,fun _ => rfl,fun _ => rfl,rfl⟩)
    exact ⟨_,_,same,(live.thin (by decide)).trans kept,diff,tail⟩
  obtain ⟨_,_,tail⟩ := rest.local_step (pc := some 22) (test := fun _ => True) (by
    intro _ _
    exact ⟨_,rfl,trivial⟩)
  exact (repeat_mismatch clean tail ok).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrRequestsBorrow

@[expose] public section
/-! Recover the actual multiplicities from the successful dereference and prepare the six arguments. -/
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
open Loop.Wiring.Scratch (splitSteps locals_kept)
theorem TopState.count_view
    (st : TopState ta idx seen mem) (pos : mem (.localSlot 34) = .bits idx)
    (calls : TopMethods machine)
    (ran : Resumes machine 68 post stop (some 15) mem start) :
    ∃ mid m ms, SameSession start mid [] ∧ SavedSlots (25::topLoanKeep) mem m ∧
      ta.mults[idx]? = some (.vector ms) ∧
      m (.localSlot 31) = endView (countsPointer ta idx) ms ∧
      Resumes machine 68 post stop (some 16) m mid := by
  obtain ⟨_,_,v,held,read,same,rfl,rest⟩ :=
    ran.read (d := 31) (fn := 433) (pc := some 16) calls.mults (by decide +kernel)
      (fun _ => rfl) (st.count_wire pos)
  rw [derefVec,Loop.StdLib.sliceView] at read
  cases h : (countsPointer ta idx).load (taken 68 15 mem) with
  | none => rw [h] at read;cases read
  | some z =>
    rw [h] at read
    have src := (entry_observed (st.mults.saved held).read h).1
    cases z <;> try contradiction
    rename_i ms
    have e : endView (countsPointer ta idx) ms = v := Option.some.inj read
    subst v
    exact ⟨_,_,_,same,held.write _ (by decide),src,root_eq ..,rest⟩

def repeatValues (ta : TopArgs) (idx : Nat) (ms seen : List Datum) :=
  [allocated ta.id,Datum.bits idx,.pointer (requestPointer ta idx) none,
    endView (countsPointer ta idx) ms,endView ta.evals ta.top,.vector seen]

theorem TopState.repeat_wire
    (st : TopState ta idx seen mem)
    (tx : mem (.localSlot 23) = allocated ta.id) (num : mem (.localSlot 24) = .bits idx)
    (cfg : mem (.localSlot 25) = .pointer (requestPointer ta idx) none)
    (view : mem (.localSlot 31) = endView (countsPointer ta idx) mults) :
    Wired 68 16 mem (repeatValues ta idx mults seen) topBase := by
  have first : front 68 16 mem = lastFront 68 16 0 mem := rfl
  have step₀ := front_step (i := 68) (j := 16) (off := 0)
    (by intro block hit; cases hit; rfl)
    (borrow_run (dst := 30) (a := 57627) (b := 20909) (c := 533) (e := 50249) view)
  have eq := first.trans step₀
  let m₀ := replace (replace (replace mem (.localSlot 30)
    (endView (countsPointer ta idx) mults)) (.localSlot 32) .vacant) (.localSlot 37) .vacant
  have first₀ : front 68 16 mem = lastFront 68 16 3 m₀ := eq
  have next := front_step (i := 68) (j := 16) (off := 3)
    (by intro b hit; cases hit; rfl)
    (borrow_run (dst := 37) (a := 57613) (b := 31297) (c := 533) (e := 57629)
      (show m₀ (.localSlot 4) = endView ta.evals ta.top from st.top))
  constructor <;> rw [taken,first₀,next] <;> unfold m₀ <;>
    rw [←overwrite tx,←overwrite num,←overwrite cfg,←overwrite st.tickets]
  · rfl
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

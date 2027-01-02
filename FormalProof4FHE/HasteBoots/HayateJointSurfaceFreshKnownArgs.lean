module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKnownInstall

@[expose] public section
/-! Preserve the public profile and transcript reference up to both shape queries in method 59. -/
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
structure KnownArgs (mem : Heap) (tr pp : Addr) (num width : Nat) : Prop where
  tx : mem (.localSlot 1) = .pointer tr none
  param : mem (.localSlot 2) = .pointer pp none
  outer : OuterRef pp
  numVars : (geometryWord pp 0).load mem = some (.bits num)
  widthEq : (geometryWord pp 1).load mem = some (.bits width)

theorem KnownArgs.kept (args : KnownArgs mem tr pp num width)
    (saved : SavedSlots [1,2] mem after) : KnownArgs after tr pp num width :=
  ⟨(saved.slot_eq (by decide)).trans args.tx,(saved.slot_eq (by decide)).trans args.param,
    args.outer,(saved.load (a₀ := geometryWord pp 0) args.outer).trans args.numVars,
    (saved.load (a₀ := geometryWord pp 1) args.outer).trans args.widthEq⟩

def knownPrior : Loop.Incoming
  | 2 => some 0
  | 4 => some 2
  | 5 => some 4
  | 6 => some 5
  | 10 => some 6
  | 12 => some 10
  | 14 => some 12
  | 16 => some 14
  | 18 => some 16
  | 19 => some 18
  | 21 => some 19
  | 23 => some 21
  | _ => none

theorem known_unique : Loop.Wiring.Prelude.certified 59 knownPrior = true := by decide +kernel

def beforeVars : List Nat := [0,2,4,5,6,10,12,14,16,18]

theorem KnownMethods.kept_step (methods : KnownMethods machine compute) (safe : ReadOnly machine)
    (pc : j ∈ beforeVars) (step : Transition machine 59 j mem after) :
    SavedSlots [1,2] mem after := by
  simp only [beforeVars,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · obtain ⟨_,_,pure⟩ := pure_step (d := 15) (fn := 287) step
      (recorded_read methods.context) rfl
    exact pure.kept (by decide +kernel) (by decide)
  · exact step.kept safe (by decide +kernel)
  · exact step.kept safe (by decide +kernel)
  · exact quiet_saved step methods.point.drop (by decide +kernel) (by decide +kernel)
  · obtain ⟨_,_,pure⟩ := pure_step (d := 25) (fn := 1650) step
      (recorded_read methods.values) rfl
    exact pure.kept (by decide +kernel) (by decide)
  · obtain ⟨_,_,pure⟩ := pure_step (d := 23) (fn := 324) step
      (recorded_read methods.copy) rfl
    exact pure.kept (by decide +kernel) (by decide)
  · obtain ⟨_,_,pure⟩ := pure_step (d := 21) (fn := 325) step
      (recorded_read methods.norm) rfl
    exact pure.kept (by decide +kernel) (by decide)
  · obtain ⟨_,_,pure⟩ := pure_step (d := 4) (fn := 1652) step
      methods.unit rfl
    exact pure.kept (by decide +kernel) (by decide)
  · exact quiet_saved step methods.point.drop (by decide +kernel) (by decide +kernel)
  · exact quiet_saved step methods.point.drop (by decide +kernel) (by decide +kernel)

theorem KnownMethods.kept (methods : KnownMethods machine compute) (safe : ReadOnly machine)
    (seq : Walk machine 59 pcs mem after) (all : pcs ⊆ beforeVars) :
    SavedSlots [1,2] mem after := by
  induction seq with
  | nil => exact Loop.Wiring.Scratch.unchanged ..
  | cons step _ ih =>
    exact (methods.kept_step safe (all List.mem_cons_self) step).trans
      (ih fun _ h => all (List.mem_cons_of_mem _ h))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

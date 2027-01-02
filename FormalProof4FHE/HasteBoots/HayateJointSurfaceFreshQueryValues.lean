module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshQueryArguments

@[expose] public section
/-! Show that public matrix points survive Rust frame relocation, then identify the exact queried row at every position. -/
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
open HayateRustUllbcRelocate (map_eq)
def FixedPairs (compute : PairMethod) :=
  ∀ ns z, compute (primeCells ns) = some (.ok z) → ∀ rename, value rename (matrixPair z) = matrixPair z

theorem PointCoordinates.fixed (data : PointCoordinates compute label width num ops vals)
    (stable : FixedPairs compute) (rename : Root → Root) :
    vals.map (value rename) = vals := by
  induction data with
  | nil => rfl
  | cons _ _ pair _ ih =>
    rw [List.map_cons,stable _ _ pair rename,ih]

theorem PointReturned.plain (trace : PointReturned compute label num width ops q)
    (stable : FixedPairs compute) :
    ∃ vs, q = .vector vs ∧ PointCoordinates compute label width num ops vs := by
  obtain ⟨vs,seq,eq⟩ := trace.exported
  exact ⟨vs,by rw [eq,seq.fixed stable],seq⟩

theorem PointReturned.fixed (trace : PointReturned compute label num width ops q)
    (stable : FixedPairs compute) (rename : Root → Root) : value rename q = q := by
  obtain ⟨vs,rfl,seq⟩ := trace.plain stable
  rw [value,map_eq,seq.fixed stable]

theorem KnownDraw.result (draw : KnownDraw compute num width ops q)
    (stable : FixedPairs compute) :
    ∃ vs, q = okValue 592 (.vector vs) ∧
      PointReturned compute knownChallenge num width ops (.vector vs) := by
  obtain ⟨w,trace,ret⟩ := draw
  rw [trace.fixed stable] at ret
  obtain ⟨vs,rfl,_⟩ := trace.plain stable
  exact ⟨vs,ret,trace⟩

def SampledAt (solo : Bool) (compute : PairMethod) (num width : Nat)
    (ops : List Token) (q : Datum) (n : Nat) :=
  ∃ v, PointReturned compute knownChallenge num width ops v ∧
    if solo then n = 0 ∧ q = v else ∃ vs, q = .vector vs ∧ vs[n]? = some v

def SampledInputs (solo : Bool) (compute : PairMethod) (num width : Nat)
    (frames : Fin k → Window) (q : Datum) :=
  ∀ i, SampledAt solo compute num width (frames i).body q i.val

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

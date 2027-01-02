module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBuildPath

@[expose] public section
/-! Follow the Rust result branch and destructuring move into the exact schedule vector. -/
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
open Loop.Wiring.Scratch (splitSteps locals_kept)
variable {ids : Fin 4 → Digest} {lo len cell : Nat} {m : Heap} {arg body : Datum}
open HayateRustUllbcEffects (base)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (away root_eq)
open Parents (Prepared)
variable {pin total : Nat} {table₀ : Addr} {fields₀ : HeaderData}
    {dims : Dimensions} {test₀ : DigitTest} {mid₀ : Heap}
open HayateRustMir (Tick SiteRef)
open HayateRustVerifiers (role)
variable {ref : SiteRef} {x₁ y₁ : S} {qs : List (Passage S)} {ys : List Datum}
    {ans₁ : Reply} {a₁ : Call α} {fuel₁ depth₁ : Nat} {post₁ : Heap} {bb : Bool}
variable {pts input head₀ tail₀ : Datum} {reg : List Datum} {out : Option (List Datum)}
variable {build : SwitchBuilders} {P : Heap → Prop}
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {arg₁ arg₂ : Datum} {r : Passage S} {m₄ m₅ m₆ m₇ m₈ : Heap}
def buildResultSlot (solo : Bool) := if solo then 297 else 471
def buildFlowSlot (solo : Bool) := if solo then 296 else 470
def buildBranch (solo : Bool) := if solo then 255 else 352
def buildTag (solo : Bool) := if solo then 259 else 353

def buildTail (solo : Bool) := [buildBranch solo,buildTag solo,buildEnd solo]

theorem build_failure (path : Walk lib (endpointMethod solo) (buildTail solo) mem after)
    (live : v.present = some v)
    (err : mem (.localSlot (buildResultSlot solo)) = .data 609 (some 1) [v]) : False := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  let bad := Datum.data 608 (some 1) [.data 583 (some 1) [v]]
  have broke : m (.localSlot (buildFlowSlot solo)) = bad := by
    exact branch.observed (d := buildFlowSlot solo) (by
      intro x fuel depth
      rw [←overwrite err]
      cases v <;> try contradiction
      all_goals cases solo <;> rfl)
  have flow : m' (.localSlot (buildFlowSlot solo)) = bad := by
    exact tag.observed (d := buildFlowSlot solo) (by
      intro x fuel depth
      rw [←overwrite broke]
      cases solo <;> rfl)
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := last.single
  have exec : (source (endpointMethod solo) (buildEnd solo)).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite flow] at exec
  have no : (source (endpointMethod solo) (buildEnd solo)).bind
      (fun b => localSteps b.body (replace p.mem (.localSlot (buildFlowSlot solo)) bad)) =
        none := by cases solo <;> rfl
  rw [no] at exec
  contradiction

theorem build_success (path : Walk lib (endpointMethod solo) (buildTail solo) mem after)
    (ok : mem (.localSlot (buildResultSlot solo)) = claimResult true (some reg)) :
    after (.localSlot (stageLocal solo)) = .vector reg := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  have good : m (.localSlot (buildFlowSlot solo)) = .data 608 (some 0) [.vector reg] := by
    apply branch.observed
    intro x fuel depth
    rw [←overwrite ok]
    cases solo <;> rfl
  have flow : m' (.localSlot (buildFlowSlot solo)) = .data 608 (some 0) [.vector reg] := by
    apply tag.observed
    intro x fuel depth
    rw [←overwrite good]
    cases solo <;> rfl
  apply last.single.observed
  intro x fuel depth
  rw [←overwrite flow]
  cases solo <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

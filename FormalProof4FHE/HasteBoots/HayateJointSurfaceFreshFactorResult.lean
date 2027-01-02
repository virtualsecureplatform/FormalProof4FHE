module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorInstall

@[expose] public section
/-! Use both successful factor continuations to exclude a Rust error and identify the live row vector. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
variable {cells₀ endRows : List Datum} {ty off : Nat} {place : Place}
variable {q₀ : Passage (State α T)} {ps₁ : List (Passage (State α T))}
variable {expected equality factorRow : List Datum} {ans₂ : Reply}
    {m₉ m₁₀ m₁₁ m₁₂ m₁₃ m₁₄ m₁₅ m₁₆ : Heap}
variable {shape : ShapeBuilder} {sh : Datum}
open Loop.Wiring.Prelude (keyConfig)
variable {a₀ b₀ z₀ : Datum} {cfgRef shapePtr endPtr : Addr}
    {answers : List Datum} {qvs : List Datum}
def factorResultSlot (solo : Bool) := if solo then 254 else 26
def factorFlowSlot (solo : Bool) := if solo then 253 else 25
def factorBranch (solo : Bool) := if solo then 220 else 31
def factorTag (solo : Bool) := if solo then 221 else 32

def factorEnd (solo : Bool) := if solo then 222 else 33
def factorSlot (solo : Bool) := if solo then 252 else 24

def factorTail (solo : Bool) := [factorBranch solo,factorTag solo,factorEnd solo]

def errorTail (solo verify : Bool) : List Nat :=
  if verify then (if solo then [233,236,240] else [44,45,46]) else factorTail solo

def errorEnd (solo verify : Bool) :=
  if verify then (if solo then 240 else 46) else factorEnd solo

def errorResult (solo verify : Bool) :=
  if verify then (if solo then 280 else 64) else factorResultSlot solo

def errorFlow (solo verify : Bool) :=
  if verify then (if solo then 279 else 63) else factorFlowSlot solo

theorem end_error {verify : Bool} (path : Walk lib (endMethod solo) (errorTail solo verify) mem after)
    (live : v.present = some v)
    (err : mem (.localSlot (errorResult solo verify)) = .data (if verify then 182 else 607) (some 1) [v]) : False := by
  rw [show errorTail solo verify = [if verify then (if solo then 233 else 44) else factorBranch solo,
    if verify then (if solo then 236 else 45) else factorTag solo,errorEnd solo verify] by
      cases solo <;> cases verify <;> rfl] at path
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  let bad := Datum.data (if verify then 585 else 606) (some 1) [.data 583 (some 1) [v]]
  have broke : m (.localSlot (errorFlow solo verify)) = bad := by
    exact branch.observed (d := errorFlow solo verify) (by
      intro x fuel depth
      rw [←overwrite err]
      cases v <;> try contradiction
      all_goals cases solo <;> cases verify <;> rfl)
  have flow : m' (.localSlot (errorFlow solo verify)) = bad := by
    exact tag.observed (d := errorFlow solo verify) (by
      intro x fuel depth
      rw [←overwrite broke]
      cases solo <;> cases verify <;> rfl)
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := last.single
  have exec : (source (endMethod solo) (errorEnd solo verify)).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite flow] at exec
  have no : (source (endMethod solo) (errorEnd solo verify)).bind
      (fun b => localSteps b.body (replace p.mem (.localSlot (errorFlow solo verify)) bad)) =
        none := by cases solo <;> cases verify <;> rfl
  rw [no] at exec
  contradiction

theorem factor_success (path : Walk lib (endMethod solo) (factorTail solo) mem after)
    (ok : mem (.localSlot (factorResultSlot solo)) = factorReply (some reg)) :
    after (.localSlot (factorSlot solo)) = .vector reg := by
  obtain ⟨m,branch,path⟩ := path.uncons
  obtain ⟨m',tag,last⟩ := path.uncons
  have good : m (.localSlot (factorFlowSlot solo)) = .data 606 (some 0) [.vector reg] := by
    apply branch.observed
    intro x fuel depth
    rw [←overwrite ok]
    cases solo <;> rfl
  have flow : m' (.localSlot (factorFlowSlot solo)) = .data 606 (some 0) [.vector reg] := by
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

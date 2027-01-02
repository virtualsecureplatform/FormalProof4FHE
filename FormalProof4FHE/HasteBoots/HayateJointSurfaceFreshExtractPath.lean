module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshExtractVisit

@[expose] public section
/-! Match the terminal call to the point consumed by the switch builders on the same execution. -/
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
def extractStart (solo : Bool) := if solo then 195 else 307

def extractTail (solo : Bool) : List Nat :=
  if solo then [195,198,199,200,202,206,210,215,218,220,221,222,224,228,231,233,236,240,244] else [307,311,313,315]

def extractPrior (solo : Bool) : Incoming :=
  if solo then fun
    | 195 => some 192
    | 198 => some 195
    | 199 => some 198
    | 200 => some 199
    | 202 => some 200
    | 206 => some 202
    | 210 => some 206
    | 215 => some 210
    | 218 => some 215
    | 220 => some 218
    | 221 => some 220
    | 222 => some 221
    | 224 => some 222
    | 228 => some 224
    | 231 => some 228
    | 233 => some 231
    | 236 => some 233
    | 240 => some 236
    | 244 => some 240
    | 247 => some 244
    | _ => none
  else fun
    | 307 => some 302
    | 311 => some 307
    | 313 => some 311
    | 315 => some 313
    | 318 => some 315
    | _ => none

def beforeExtract (solo : Bool) : List Nat :=
  beforeCheck solo ++ (prepareDigitPC solo ::
    (beforeBuild solo).filter (fun j => j < extractBlock solo))

set_option maxRecDepth 180000 in
set_option maxHeartbeats 190000000 in
theorem extract_unique (solo : Bool) :
    onceAt (endpointMethod solo) (extractBlock solo) (beforeExtract solo) = true ∧
    uniqueFrom (endpointMethod solo) (extractPrior solo) = true := by
  cases solo <;> decide +kernel

theorem extract_transfer (init : KeyOrigin machine input₀ packet k)
    (visit : VisitedFrame machine point input₀ fuel depth (endpointMethod solo)
      start mem xs post ans stop a ps₁)
    (call : Occurs ps₁ (extractBlock solo) q₀)
    (end₀ : ExecutedOutput machine point input₀ solo pts) :
    ∃ after, Walk machine (endpointMethod solo) (extractTail solo) q₀.after after ∧
      TerminalRead solo after pts := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,frame,seen,read⟩ := end₀
  cases role_path_unique init visit frame (by cases solo <;> decide)
  have top := visit.2.1.top
  have run := visit.2.2.2
  obtain ⟨once,cert⟩ := extract_unique solo
  obtain ⟨_,first,path⟩ := seen.segment (pcs := extractTail solo) (src := extractStart solo)
    run cert top (by cases solo <;> rfl)
  obtain ⟨_,early,same,_⟩ := first.previous (j := extractBlock solo) run cert top
    (by cases solo <;> decide) (by cases solo <;> rfl)
  cases unique_occurrence once top run call early
  exact ⟨_,same ▸ path,read⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

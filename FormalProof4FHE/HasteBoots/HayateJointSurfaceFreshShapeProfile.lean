module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshShapeGuards

@[expose] public section
/-! Read the checked key profile throughout the prefix of either switch invocation. -/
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
theorem Storage.extraction_words {words : List ProfileWord} (safe : Storage lib) (start : HasTranscript origin)
    (params : SwitchParameters origin ids words)
    (seen : Before lib (endpointMethod solo) j origin mem)
    (pc₀ : (beforeExtract solo).contains j = true) :
    SwitchParameters mem ids words := by
  obtain ⟨id,initial⟩ := start
  obtain ⟨closed,checked,_⟩ := extract_profile_path solo
  have hold : Shielded true [1,2] origin mem := by
    apply seen.induct (F := Shielded true [1,2] origin) closed
      (by cases solo <;> decide) pc₀ (Shielded.refl _ _ _)
    intro n m m' live prior held tr
    have current := (held.slot List.mem_cons_self).trans initial
    have code := List.all_eq_true.mp checked n (by simpa using live)
    cases solo
    · exact held.trans (safe.guarded_step rfl tr code (batch_loans safe prior.prior current (by decide)))
    exact held.trans (safe.guarded_step rfl tr code (single_loans safe prior.prior current))
  obtain ⟨arg,ptr,sec,data⟩ := params
  exact ⟨(hold.slot (by decide)).trans arg,ptr,sec,data.stage_kept sec hold⟩

theorem Storage.extraction_profile (safe : Storage lib) (start : HasTranscript origin)
    (params : SwitchParameters origin ids (keyWords num width))
    (seen : Before lib (endpointMethod solo) j origin mem)
    (pc₀ : (beforeExtract solo).contains j = true) :
    SwitchParameters mem ids (keyWords num width) :=
  safe.extraction_words start params seen pc₀

abbrev ShapeBuilder := Nat → Nat → Option Datum

def shapeCall (shape : ShapeBuilder) : PureFn := fun _ xs =>
  match xs with
  | [.bits n,.bits w] => shape n w
  | _ => none

def profileStock (other : Other) : Other
  | 109 => profileReader 0
  | 77 => profileReader 1
  | fn => other fn

structure ShapeMethods (lib : Imports S) (shape : ShapeBuilder) (other : Other) : Prop where
  directVars : ReadOnlyAt lib 19 182 (profileReader 0)
  directWidth : ReadOnlyAt lib 19 186 (profileReader 1)
  single : ReadOnlyAt lib 19 189 (shapeCall shape)
  batch : ReadOnlyAt lib 20 295 (shapeCall shape)
  batchWidth : other 77 = profileReader 1
  batchVars : other 109 = profileReader 0

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

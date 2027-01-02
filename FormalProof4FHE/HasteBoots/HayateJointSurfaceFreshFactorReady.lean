module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshFactorFeed

@[expose] public section
/-! Follow the eight argument moves into the common factor checker on both paths. -/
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
open Parents (localPointer)
variable {checks : EndChecks} {sub₀ : Datum}
variable {cfg₀ ac₀ mask₀ proof₀ : Addr} {acc masks values terms : List Datum}
    {scalar nf : Nat}
open Parents (apart)
def makeAt (solo : Bool) := if solo then 218 else 30

structure FactorReady (solo : Bool) (cfg₀ ac₀ mask₀ proof₀ : Addr)
    (num width : Nat) (acc masks : List Datum) (scalar : Nat) (rows values : List Datum)
    (mem : Heap) : Prop where
  cfg : mem (.localSlot (if solo then 255 else 27)) = .pointer cfg₀ none
  stride : mem (.localSlot (if solo then 256 else 28)) = .bits width
  vars : mem (.localSlot (if solo then 257 else 29)) = .bits num
  ends : mem (.localSlot (if solo then 258 else 30)) = endView ac₀ acc
  mask : mem (.localSlot (if solo then 262 else 37)) = endView mask₀ masks
  body : mem (.localSlot (if solo then 266 else 44)) = .data 5 none [.bits scalar]
  query : mem (.localSlot (if solo then 267 else 48)) = endView (factorPoint solo) rows
  valuesRef : mem (.localSlot (if solo then 272 else 53)) = endView proof₀ values
  live : ∀ m, SavedSlots (factorLoans solo) mem m →
    FactorData solo cfg₀ ac₀ mask₀ proof₀ acc masks rows values m

theorem FactorReady.result
    (ready : FactorReady solo cfg₀ ac₀ mask₀ proof₀ num width acc masks scalar rows values mem)
    (methods : FactorMethods lib checks)
    (tr : Transition lib (endMethod solo) (makeAt solo) mem after) :
    ∃ out, checks.factors (factorList num width acc masks scalar rows values) = some out ∧
      after (.localSlot (factorResultSlot solo)) = factorReply out := by
  have call : ReadOnlyAt lib (endMethod solo) (makeAt solo) checks.make := by
    cases solo
    · exact methods.batch
    exact methods.direct
  obtain ⟨m,ev,obs⟩ := pure_step (d := factorResultSlot solo) (fn := 977) tr call (by cases solo <;> rfl)
  have keep := obs.ops.kept
    (keep := if solo then [255,256,257,258,262,266,267] else [27,28,29,30,37,44,48]) (by cases solo <;> rfl)
  have loan := obs.ops.slice (lo := 0) (dst := if solo then 271 else 52)
    (a := if solo then 32374 else 28081) (b := 1371) (c := 533)
    (e := if solo then 32373 else 28080) (k := values.length) ready.valuesRef
    (by cases solo <;> rfl) (by cases solo <;> rfl)
  have data := ready.live _ (obs.saved _ (by cases solo <;> rfl))
  rw [obs.stored]
  refine data.evaluate_args (num := num) (width := width) (scalar := scalar) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ obs.answer
  · exact (obs.moved 0 (if solo then 255 else 27) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.cfg))
  · exact (obs.moved 1 (if solo then 256 else 28) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.stride))
  · exact (obs.moved 2 (if solo then 257 else 29) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.vars))
  · exact (obs.moved 3 (if solo then 258 else 30) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.ends))
  · exact (obs.moved 4 (if solo then 262 else 37) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.mask))
  · exact (obs.moved 5 (if solo then 266 else 44) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.body))
  · exact (obs.moved 6 (if solo then 267 else 48) (by cases solo <;> rfl)).trans
      (congrArg some ((keep.slot_eq (by cases solo <;> decide)).trans ready.query))
  exact (obs.moved 7 (if solo then 271 else 52) (by cases solo <;> rfl)).trans (congrArg some loan)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

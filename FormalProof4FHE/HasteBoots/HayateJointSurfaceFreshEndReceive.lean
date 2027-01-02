module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndMirror

@[expose] public section
/-! Read the indexed output tuple and the two fields of the submitted extraction record. -/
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
variable {pack₀ tablePtr tx₀ : Addr} {tmp tmpTy : Nat} {extra : Datum}
open HayateRustUllbcHeap (operand)
variable {g₀ : TerminalCell} {gates : Fin total → TerminalCell}
open HayateRustUllbcRelocate (map_eq)
theorem TerminalCell.Indexed.receive
    (row : g₀.Indexed fields₀ endRows n) (fixed : g₀.Fixed)
    (cfg : cfg₀.load mem = some keyConfig)
    (table : tablePtr.load mem = some (storedBatch fields₀ extra))
    (proof : proof₀.load mem = some (.vector endRows))
    (k : Nat) (xs : List Datum) :
    g₀.Loaded (migrate push cfg₀) (migrate push tablePtr) (migrate push proof₀) n (enter k mem xs) := by
  have ends : (extractColumn tablePtr 0 n).load mem = some (.vector g₀.acc) := by
    rw [extractColumn,Addr.load,Addr.load,table]
    change fields₀.endpoints[n]?.bind Datum.present = _
    rw [row.acc]
    rfl
  have masks : (extractColumn tablePtr 1 n).load mem = some (.vector g₀.mask) := by
    rw [extractColumn,Addr.load,Addr.load,table]
    change fields₀.masks[n]?.bind Datum.present = _
    rw [row.mask]
    rfl
  have body : (extractColumn tablePtr 2 n).load mem = some g₀.bodyCell := by
    rw [extractColumn,Addr.load,Addr.load,table]
    change fields₀.bodies[n]?.bind Datum.present = _
    rw [row.body]
    rfl
  obtain ⟨opening,submitted⟩ := row.proof
  have ex : (proof₀.element n).load mem = some (g₀.extraction opening) := by
    rw [Addr.load,proof]
    change endRows[n]?.bind Datum.present = _
    rw [submitted]
    rfl
  have values : (proofValue proof₀ n).load mem = some (.vector g₀.values) := by
    rw [proofValue,Addr.load,ex]
    rfl
  have zero : (proofZero proof₀ n).load mem = some g₀.zero := by
    rw [proofZero,Addr.load,ex]
    exact fixed.active
  exact ⟨⟨outer_enter cfg rfl k xs,
    outer_enter ends (by rw [value,map_eq,fixed.endpoints]) k xs,
    outer_enter masks (by rw [value,map_eq,fixed.masks]) k xs,
    outer_enter body rfl k xs,
    outer_enter values (by rw [value,map_eq,fixed.results]) k xs⟩,
    outer_enter zero fixed.proof k xs⟩

theorem BatchLayout.enter
    (layout : BatchLayout pack₀ cfg₀ tablePtr sh mem)
    (fixed : value push sh = sh) (k : Nat) (xs : List Datum) :
    BatchLayout (migrate push pack₀) (migrate push cfg₀) (migrate push tablePtr) sh (enter k mem xs) := by
  have one := (mirror k mem xs).load (layoutField pack₀ 1)
  have two := (mirror k mem xs).load (layoutField pack₀ 2)
  rw [layout.setup,Option.map_some] at one
  rw [layout.data,Option.map_some] at two
  exact ⟨Parents.outer_push _,(outer_enter layout.shape fixed k xs).read,one,two⟩

theorem BatchSeparate.enter
    (diff : BatchSeparate pack₀ cfg₀ tablePtr proof₀ id)
    (pack : OuterRef pack₀) (cfg : OuterRef cfg₀) (table : OuterRef tablePtr) (proof : OuterRef proof₀) :
    BatchSeparate (migrate push pack₀) (migrate push cfg₀) (migrate push tablePtr)
      (migrate push proof₀) (2*id + 1) :=
  ⟨push_separate pack diff.layout,push_separate cfg diff.setup,push_separate table diff.data,
    push_separate proof diff.proof⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshEndCells

@[expose] public section
/-! Carry a gate's projected inputs into nested frames using the caller heap correspondence. -/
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
theorem outer_enter (loaded : ptr.load mem = some v)
    (fixed : value push v = v) (k : Nat) (xs : List Datum) :
    OuterRead (migrate push ptr) v (enter k mem xs) := by
  refine ⟨Parents.outer_push _,?_⟩
  rw [(mirror k mem xs).load,loaded,Option.map_some,fixed]

theorem OuterRead.enter (read : OuterRead ptr v mem)
    (fixed : value push v = v) (k : Nat) (xs : List Datum) :
    OuterRead (migrate push ptr) v (enter k mem xs) :=
  outer_enter read.read fixed k xs

theorem TerminalCell.Loaded.saved
    (loaded : g₀.Loaded cfg₀ tablePtr proof₀ n mem)
    (kept : SavedSlots keep mem after) :
    g₀.Loaded cfg₀ tablePtr proof₀ n after :=
  ⟨loaded.1.saved kept,loaded.2.saved kept⟩

theorem TerminalCell.Loaded.write
    (loaded : g₀.Loaded cfg₀ tablePtr proof₀ n mem)
    (diff : BatchSeparate pack₀ cfg₀ tablePtr proof₀ id) (r : Datum) :
    g₀.Loaded cfg₀ tablePtr proof₀ n (replace mem (.allocation id) r) :=
  ⟨loaded.1.write diff r,loaded.2.away r diff.proof⟩

theorem TerminalCell.Loaded.enter
    (loaded : g₀.Loaded cfg₀ tablePtr proof₀ n mem)
    (fixed : g₀.Fixed) (k : Nat) (xs : List Datum) :
    g₀.Loaded (migrate push cfg₀) (migrate push tablePtr) (migrate push proof₀) n (enter k mem xs) := by
  obtain ⟨r,z⟩ := loaded
  exact ⟨⟨r.config.enter rfl k xs,
    r.ends.enter (by rw [value,map_eq,fixed.endpoints]) k xs,
    r.mask.enter (by rw [value,map_eq,fixed.masks]) k xs,
    r.body.enter rfl k xs,
    r.proofValueAt.enter (by rw [value,map_eq,fixed.results]) k xs⟩,z.enter fixed.proof k xs⟩

theorem push_separate (out : OuterRef ptr) (apart₀ : base ptr ≠ some (.allocation id)) :
    base (migrate push ptr) ≠ some (.allocation (2*id + 1)) := by
  induction ptr with
  | root r =>
    cases r with
    | localSlot d => exact (out d rfl).elim
    | global d => nofun
    | allocation d =>
      change some (Root.allocation (2*d+1)) ≠ some (.allocation (2*id+1))
      have diff : d ≠ id := by rintro rfl;exact apart₀ rfl
      simp only [ne_eq,Option.some.injEq,Root.allocation.injEq]
      omega
  | staticText => nofun
  | field _ _ _ ih | element _ _ ih | metadata _ ih | slice _ _ ih => exact ih out apart₀

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

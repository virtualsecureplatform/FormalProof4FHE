module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshZeroForward

@[expose] public section
/-! A transparent return preserves both the value of the last call and its transcript. -/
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
open HayateRustMir (Callee)
variable {flag : Bool} {D : Type} {mark : D} {v₁ : Datum}
theorem passage_head
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some j) mem x ps) :
    ∃ p qs, ps = p :: qs ∧ p.number = j ∧ p.mem = mem ∧ p.start = x ∧
      p.Valid (handler lib fuel depth) lib.cleanup i ∧
      Execution (handler lib fuel depth) lib.cleanup i post y p.next p.after p.stop qs := by
  cases ps with
  | nil => cases run
  | cons p qs =>
    obtain ⟨pos,first,begin₀⟩ := Loop.begins run
    obtain ⟨valid,rest⟩ := Loop.at_tail (pre := []) run (show p :: qs = [] ++ p :: qs from rfl)
    exact ⟨p,qs,rfl,Option.some.inj pos.symm,first.symm,begin₀.symm,valid,rest⟩

theorem quiet_state (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (site : p.number = j) (pure₀ : (source i j).any (fun b => quiet b.exit) = true) :
    p.stop = p.start := by
  simp only [←site,valid.hit,Option.any_some] at pure₀
  have called := valid.called
  cases event : p.event with
  | none => rw [event] at called; exact called.absent.2.2
  | some ev =>
    rw [event] at called
    obtain ⟨⟨_,_,out⟩,_⟩ := called.visible
    rw [out] at pure₀
    contradiction

theorem zero_finish (run : Execution (handler lib fuel depth) lib.cleanup 25 post y
    (some 2) mem x ps) : post (.localSlot 0) = mem (.localSlot 0) ∧ y = x := by
  obtain ⟨p,qs,_,here,rfl,rfl,valid,rest⟩ := passage_head run
  have data : beforeDrop 25 2 p.mem = some (p.mem (.localSlot 0)) := rfl
  have clean : (source 25 2).any (fun b => quiet b.exit) = true := rfl
  have last : (source 25 2).map (fun b => b.exit) = some .ret := rfl
  have fixed := quiet_state valid here clean
  simp only [←here,valid.hit,Option.any_some] at clean
  simp only [←here,valid.hit,Option.map_some,Option.some.injEq] at last
  simp only [beforeDrop,←here,valid.hit,Option.bind_some,valid.localRun,Option.map_some,
    Option.some.injEq] at data
  have out := valid.leaves
  rw [Loop.quiet_frame valid.called clean,last,HayateRustUllbcExit.leave] at out
  obtain ⟨_,_,out⟩ := Option.bind_eq_some_iff.mp out
  obtain ⟨next,state⟩ := Prod.mk.inj (Option.some.inj out)
  obtain ⟨heap,clock,_⟩ := rest.end_state next.symm
  rw [heap,←state]
  exact ⟨data,clock.trans fixed⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectCarry

@[expose] public section
/-! Bind the checked single-switch registry to the actual digit count and the direct verifier's tuple. -/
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
open HayateRustTokens (Token)
open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcRelocate (value push pop)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
open Parents (Existing ambient localPointer)
open Loop.Wiring (front)
variable {T : Type} {machine : Imports (State α T)}
    {start stop mid : State α T} {post : Heap} {x y : S} {pc : Option Nat}
    {fuel depth : Nat} {ans : Reply} {spec : ImportRecord}
    {num width idx : Nat} {tr : Addr} {ns : List Nat} {vals : List Datum}
    {ops : List Token} {f : PureFn} {v : Datum}
    {ps : List (Passage S)} {p p' e : Passage S} {ev : Receipt}
    {a : Call α} {id tag : Nat} {fs : FoldSite}
    {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {pw : PowerMethods} {main : Bool} {gp : FoldParams}
open Loop (Incoming uniqueFrom)
open NativeRootMessage (Digest)
variable {ids : Fin 4 → Digest} {back : Incoming} {r : Passage S}
    {z : Datum} {result : List Datum} {t₁ t₂ : Heap} {P : Heap → Prop}
variable {ℓ : Nat} {proofs weights : List Datum} {keys gates : Datum}
    {shape : ShapeBuilder} {dims : Dimensions} {test₀ : DigitTest}
    {rs : List (List Datum)} {sh : Datum}
open HayateRustUllbcEffects (base)
variable {nf : Nat} {terms : List Datum} {q : Passage S} {ev₁ ev₂ : Receipt}
variable {build₀ : Nat → Nat → Nat → Option Datum}
variable {b : Bool} {zv : Datum} {m₄ m₅ : Heap}
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {out : Option (List Datum)} {reg : List Datum}
    {x₁ y₁ : S} {ans₁ : Reply} {a₁ : Call α} {ps' : List (Passage S)}
    {xs₁ : List Datum} {fuel₁ depth₁ : Nat} {post₁ : Heap} {sq : Datum}
def SwitchStageArgs (build : SwitchBuilders) (rows reg : List Datum) :=
  ∃ args, build.direct args = some (some reg) ∧ args[0]? = some (.bits 13) ∧
    args[4]? = some (.tuple rows)

theorem switch_stage_args
    (calls : BuildMethods lib build)
    (count : mem (.localSlot 54) = .bits 13) (product : mem (.localSlot 184) = .tuple rows)
    (steps : Walk lib 19 [247,249,252,255,259,262] mem after)
    (result : after (.localSlot 295) = .vector reg) :
    SwitchStageArgs build rows reg := by
  obtain ⟨m₁,first,steps⟩ := steps.uncons
  obtain ⟨m₂,second,steps⟩ := steps.uncons
  obtain ⟨_,third,rest⟩ := steps.uncons
  obtain ⟨u,_,left⟩ := pure_step (d := 301) (fn := 980) first calls.directInputs rfl
  have word : u (.localSlot 298) = .bits 13 := by
    refine left.ops.extract (lo := 5) (len := 1) count rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have n := ((left.after_locals (keep := [298]) rfl (by decide)).slot_eq
    List.mem_cons_self).trans word
  have claim := ((left.kept (keep := [184]) rfl (by decide)).slot_eq
    List.mem_cons_self).trans product
  obtain ⟨v,_,right⟩ := pure_step (d := 307) (fn := 981) second calls.directOutputs rfl
  have carried : v (.localSlot 305) = .tuple rows := by
    refine right.ops.extract (lo := 6) (len := 1) claim rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have n' := ((right.kept (keep := [298]) rfl (by decide)).slot_eq List.mem_cons_self).trans n
  have value₀ := ((right.after_locals (keep := [305]) rfl (by decide)).slot_eq
    List.mem_cons_self).trans carried
  obtain ⟨_,ev,obs⟩ := pure_step (d := 297) (fn := 982) third calls.single rfl
  have keep := obs.ops.kept (keep := [298,305]) rfl
  obtain ⟨out,run,ans⟩ := Option.map_eq_some_iff.mp obs.answer
  have same := direct_accepted (out := out) rest result (obs.stored.trans ans.symm)
  exact ⟨_,same ▸ run,
    (obs.moved 0 298 rfl).trans (congrArg some ((keep.slot_eq (by decide)).trans n')),
    (obs.moved 4 305 rfl).trans (congrArg some ((keep.slot_eq (by decide)).trans value₀))⟩

theorem ProductSource.switch_registry
    (src₀ : ProductSource lib pick entry .key packet 1 num width build₀)
    (calls : BuildMethods lib build)
    (visit : VisitedFrame lib pick entry fuel depth 19 x mem xs post ans y a ps)
    (seen : Occurs ps 153 p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 308 (.tuple rows))
    (used : Occurs ps 288 r) (slot₀ : r.mem (.localSlot 295) = .vector reg) :
    SwitchStageArgs build rows reg := by
  have run := visit.2.2.2
  obtain ⟨_,hit,held⟩ := staged (solo := true) src₀.init.storage run used slot₀
  obtain ⟨_,first,steps⟩ := hit.segment (pcs := buildRoute true) (src := 247)
    run (build_incoming true) visit.2.1.top rfl
  obtain ⟨n,pv⟩ := src₀.switch_claim visit seen event ret first
  exact switch_stage_args calls n pv (steps.append (.cons (hit.move run) (.nil _))) held

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

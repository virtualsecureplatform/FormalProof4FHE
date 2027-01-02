module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrAlgebraMask

@[expose] public section
/-! Connect the top-products frame to the retained caller state and ticket result. -/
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

open HayateRustUllbcStore (away root_eq)
open HayateRustUllbcHashState (message)
open HayateRustUllbcRelocate (map_eq)
open NativeTranscript (utf8)
variable {pp₀ : Addr} {c₀ arg : Datum} {bytes : Bytes} {top : List Datum}
open Parents (localPointer)
variable {tr₀ : Addr} {pts cur : List Datum}
variable {tree : TreeOperations}
open HayateLeaves (Sextic)
open Loop.Wiring (front)
variable {layer₀ : Nat} {polys rhos : List Datum} {claim update : Sextic} {poly : Datum}
    {addr₀ : Addr} {flag : Bool} {r₀ : List Datum}
variable {alg : CubicOperations}
open HayateRustUllbcEffects (base)
open HayateRustUllbcEval (tagOrBits)
variable {proof : Addr} {pairs weights : List Datum} {p₀ v₀ : Addr}
    {weight expected result₀ : Sextic} {qs : List Datum} {sum₀ : Sextic} {ns₀ : List Nat}
variable {cub : CubicOperations} {layer : LayerOperations}
variable {la : LayerArgs}
variable {read₀ : CubicRead}
variable {apply₀ : List Datum → List Datum → Option Sextic} {out eq₀ prod : Sextic}
variable {layers seen pts' cur' : List Datum}
variable {pw : List Datum} {ns' : List Nat}
open Erasure (Base instrument)
variable {draw : DrawOperations}
variable {rep : RepeatOperations} {ra : RepeatArgs} {u₀ lhs rhs : Sextic} {mults : List Datum}
variable {ta : TopArgs} {logical reps : Nat} {slots : List Datum}
open Loop.Wiring.Scratch (splitSteps locals_kept)
open HayateRustEntry (Entry)
variable {ver : Entry} {path : List (Passage (State α T))}
    {hit hit' : Passage (State α T)} {words : LookupTape}
variable {g : AlgebraArgs}
open HayateRustRun (Line)
variable {input₀ : Input α (State α T)} {point : Decode α (State α T)}
    {line : Line α S} {path₀ : List (Passage (State α T))}
    {seedHit topHit layerHit : Passage (State α T)} {ev₁ ev₂ ev₃ : Receipt}
variable {baseHit : Passage (State α T)}
theorem AlgebraChild.top_input
    (first : AlgebraChild machine path 94 68 n ops topHit ev₁)
    (run : Execution (handler machine fuel depth) machine.cleanup (algebraFor ver)
      post stop (some 0) origin start path)
    (calls : AlgebraViews machine (algebraFor ver))
    (before : Walk machine (algebraFor ver) [90,92] mem topHit.mem)
    (ready : AlgebraReady g mem) (fixed : AlgebraFixed g) :
    TopInput (algebraTopArgs g) (enter 68 ev₁.taken ev₁.request.values) ∧
    SavedSlots algebraKeep mem topHit.after ∧ topHit.after (.localSlot 131) = ev₁.answer.value := by
  obtain ⟨_,a,b⟩ := before.uncons
  obtain ⟨k₁,tx,reqs,cnt⟩ := ready.count_view calls a
  obtain ⟨k₂,counts,top₀⟩ := (ready.kept k₁).eval_view calls cnt b.single
  have past := k₁.trans (k₂.thin (by decide))
  have wire := algebra_top_wire ver ((k₂.slot_eq (by decide)).trans tx)
    ((k₂.slot_eq (by decide)).trans reqs) counts top₀
  obtain ⟨_,inner⟩ := receipt_inner (k := 68) (d := 131) (first.hit.valid run)
    first.hit.pc first.event (by cases ver <;> rfl)
  obtain ⟨sent,taken₀⟩ := inner.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,_,frame,_⟩ := first.success
  have held := inner.local_writer (slot := 122) rfl (by rw [sent];rfl) live (by decide) (by decide)
  exact ⟨(ready.kept (past.trans live)).top_entry fixed sent frame.size,past.trans held,inner.stored⟩

theorem AlgebraChild.seed_input
    (second : AlgebraChild machine path 104 69 n ops seedHit ev₂)
    (run : Execution (handler machine fuel depth) machine.cleanup (algebraFor ver)
      post stop (some 0) origin start path)
    (calls : AlgebraViews machine (algebraFor ver)) (first : Occurs path 94 topHit)
    (ready : AlgebraReady g topHit.after) (fixed : AlgebraFixed g)
    (ret : topHit.after (.localSlot 131) = ticketsResult seen) :
    enter 69 ev₂.taken ev₂.request.values (.localSlot 1) = allocated 244 ∧
    enter 69 ev₂.taken ev₂.request.values (.localSlot 2) = endView (algebraEvals g) g.top ∧
    OuterRead (algebraEvals g) (.vector g.top) (enter 69 ev₂.taken ev₂.request.values) ∧
    SavedSlots algebraKeep topHit.after seedHit.after ∧
    seedHit.after (.localSlot 128) = .vector seen ∧
    seedHit.after (.localSlot 148) = ev₂.answer.value := by
  have cert := algebra_edges ver
  have steps := second.hit.from_unique (pcs := [95,96,97,98,100]) (j := 95) first run
    cert.1 (algebra_bound ver) cert.2.1 (by decide) (by decide) rfl
  obtain ⟨_,prefix₀,last⟩ := Walk.split (pre := [95,96,97,98]) (rest := [100]) steps
  obtain ⟨k₁,tickets⟩ := ticket_walk prefix₀ ret
  obtain ⟨k₂,tx,view⟩ := (ready.kept k₁).seed_view calls last.single
  have wire := algebra_seed_wire ver tx view
  obtain ⟨_,inner⟩ := receipt_inner (k := 69) (d := 148) (second.hit.valid run)
    second.hit.pc second.event (by cases ver <;> rfl)
  obtain ⟨sent,taken₀⟩ := inner.wired wire
  have live := wire.saved
  rw [←taken₀] at live
  obtain ⟨_,_,_,frame,_⟩ := second.success
  have held := inner.local_writer (slot := 122) rfl (by rw [sent];rfl) live (by decide) (by decide)
  have input := (ready.kept (k₁.trans ((k₂.trans live).thin (by decide)))).seed_entry
    fixed sent frame.size
  have keep₀ := k₂.trans held
  exact ⟨input.1,input.2.1,input.2.2,k₁.trans (keep₀.thin (by decide)),
    (keep₀.slot_eq (by decide)).trans tickets,inner.stored⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

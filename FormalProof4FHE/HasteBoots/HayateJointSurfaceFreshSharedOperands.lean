module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedEnter

@[expose] public section
/-! Derive the shared request and the equality of lengths from the same accepted parent path. -/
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

structure ProductSource (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (fs : FoldSite) (packet : Datum) (k num width : Nat) (build : ProductBuilder) : Prop where
  init : KeyOrigin lib entry packet k
  geometry : ∃ ids, StampOrigin lib entry ids ∧
    ProfileWords entry.heap (.root (.allocation 0)) (fs.words num width)
  prelude : ∃ radix other shape, PreludeMethods lib radix other ∧
    ReadOnlyAt lib 19 38 (keyRadix radix) ∧ ShapeMethods lib shape other
  numbers : RotationNumbers lib pick entry k
  word : StartedWord entry 5 6
  calls : ProductMethods lib fs build

theorem ProductSource.sample (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.weight p) (event : p.event = some ev) :
    ∃ tr, WeightInput tr k fs.main (enter 43 ev.taken ev.request.values) := by
  obtain ⟨_,_,_,std,read,_⟩ := src₀.prelude
  exact src₀.init.weight_input std read src₀.numbers src₀.word visit seen event

theorem ProductSource.operands (src₀ : ProductSource lib pick entry fs packet k num width build₀)
    (stored : InHeaderPacket packet (fs.proofAddr entry.api) (foldCell proofs keys gates))
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.weight p) (event : p.event = some ev₁)
    (ret : ev₁.answer.value = .vector weights)
    (called : Occurs ps fs.product q) (target : q.event = some ev₂) :
    proofs.length = weights.length ∧
      ∃ ptr ℓ id sh, build₀ num width fs.arity = some sh ∧
        ProductRequest fs entry.api ptr ℓ id sh (foldCell proofs keys gates) weights
          ev₂.taken ev₂.request.values := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have cert := fs.paths.1
  obtain ⟨b,view,deref,_⟩ := called.previous (j := fs.view)
    run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
  obtain ⟨c,make,shape₀,_⟩ := view.previous (j := fs.build)
    run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
  obtain ⟨r,vars,set,_⟩ := make.previous (j := fs.vars)
    run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
  obtain ⟨_,stamps,geom⟩ := src₀.geometry
  obtain ⟨_,_,_,std,read,methods⟩ := src₀.prelude
  have init := src₀.init
  have prior := vars.prefix_run run
  obtain ⟨ℓ,data⟩ := init.fold_packet (fs := fs) visit.1
  have checked := data.before_shape stored init std read src₀.calls.weights src₀.calls.checks
    visit seen event ret vars
  have live := data.retained init std read visit.1 prior (.inr rfl)
  obtain ⟨ptr,profile⟩ := init.shared_profile stamps geom visit.1 prior (.inr rfl)
  obtain ⟨id,tx⟩ := init.fold_transcript (fs := fs) std read visit.1 prior
  have start : FoldContext fs entry.api ptr ℓ id num width (foldCell proofs keys gates)
      weights r.mem :=
    ⟨profile,init.shared_width stamps geom std read methods visit.1 prior,
      init.shared_digits std read src₀.numbers visit.1 prior,checked.rows,checked.proof,
      stored _ _ live.cell,tx,live.disjoint id⟩
  obtain ⟨ready,n⟩ := start.var_read src₀.calls (vars.move run)
  rw [set] at ready n
  obtain ⟨args,sh⟩ := ready.construct src₀.calls n (make.move run)
  rw [shape₀] at args sh
  exact ⟨checked.size,ptr,ℓ,id,_,sh,args.request src₀.calls rfl (deref ▸ view.move run)
    (called.valid run) called.pc target⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshSharedLengths

@[expose] public section
/-! Successful Rust comparison equates the proof length and the sampled weight count. -/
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

structure ValidatedFold (fs : FoldSite) (api : Surface) (ℓ : Nat)
    (proofs weights : List Datum) (mem : Heap) : Prop where
  size : proofs.length = weights.length
  rows : mem (.localSlot fs.weightsSlot) = .vector weights
  proof : mem (.localSlot fs.proofSlot) = .pointer (fs.proofAddr api ℓ) none

theorem ValidatedFold.kept (ready : ValidatedFold fs api ℓ proofs weights mem)
    (saved : ∀ d ∈ fs.saved, after (.localSlot d) = mem (.localSlot d)) :
    ValidatedFold fs api ℓ proofs weights after :=
  ⟨ready.size,(saved _ List.mem_cons_self).trans ready.rows,
    (saved _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans ready.proof⟩

theorem FoldPacket.validated (data : FoldPacket fs api packet ℓ mem)
    (stored : InHeaderPacket packet (fs.proofAddr api) (foldCell proofs keys gates))
    (reader : ReadOnlyAt lib fs.parent fs.checks vecLen)
    (safe : Parents.Foreign lib)
    (size : Loop.Word mem fs.sizeSlot weights.length)
    (row : mem (.localSlot fs.weightsSlot) = .vector weights)
    (step : Transition lib fs.parent fs.checks mem m₀)
    (edge : OnEdge lib fs.parent fs.compare fs.success m₀ after) :
    ValidatedFold fs api ℓ proofs weights after := by
  obtain ⟨actual,saved,ref⟩ := data.check_count stored reader step
  have count := (saved.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans size.1
  have equal : proofs.length = weights.length := by
    apply edge.equal_words (by cases fs <;> decide) fs.validates.2.1 _ actual.2 size.2
    rw [←overwrite actual.1,←overwrite count]
    cases fs <;> rfl
  have held := Parents.retain (keep := fs.saved) edge.transition safe
    (by cases fs <;> decide +kernel)
  exact ValidatedFold.kept ⟨equal,(saved.slot_eq List.mem_cons_self).trans row,ref⟩
    fun _ hd => held.slot_eq hd

theorem FoldPacket.before_shape (data : FoldPacket fs entry.api packet ℓ (enter fs.parent mem xs))
    (stored : InHeaderPacket packet (fs.proofAddr entry.api) (foldCell proofs keys gates))
    (init : KeyOrigin lib entry packet k)
    (std : PreludeMethods lib radix other) (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (size : ReadOnlyAt lib fs.parent fs.size vecLen)
    (checks : ReadOnlyAt lib fs.parent fs.checks vecLen)
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.weight p) (event : p.event = some ev)
    (ret : ev.answer.value = .vector weights) (end₀ : Occurs ps fs.vars r) :
    ValidatedFold fs entry.api ℓ proofs weights r.mem := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have cert := fs.paths.1
  apply end₀.interval (P := ValidatedFold fs entry.api ℓ proofs weights)
    run fs.validates.1 top (by cases fs <;> rfl)
  · intro q success
    obtain ⟨b,test,edge⟩ := success.previous_edge (j := fs.compare)
      run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
    obtain ⟨c,saw,chk,_⟩ := test.previous (j := fs.checks)
      run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
    obtain ⟨l,known,len,_⟩ := saw.previous (j := fs.size)
      run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
    obtain ⟨w,got,rows,_⟩ := known.previous (j := fs.weight)
      run cert top (by cases fs <;> decide) (by cases fs <;> rfl)
    cases unique_occurrence fs.paths.2 top run seen got
    have wrote := child_receipt (seen.valid run) seen.pc event
      (k := 43) (d := fs.weightsSlot) (by cases fs <;> rfl)
    have count := weight_count (fs := fs) size (weights := weights)
      (by rw [←rows,wrote,ret]) (known.move run)
    rw [len] at count
    have here := data.retained init std read visit.1 (saw.prefix_run run) (.inl rfl)
    have checked := here.validated stored checks init.host.foreign count.1 count.2
      (chk ▸ saw.move run) edge
    exact checked.kept (fun _ h => fs.keep_validation init List.mem_cons_self (success.move run) h)
  intro j m m' hit _ tr earlier
  exact earlier.kept (fun _ h => fs.keep_validation init (List.mem_cons_of_mem _ hit) tr h)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGkrStackPaths

@[expose] public section
/-! Carry the exact matrix vector through map_err, branch and move. -/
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
open Loop.Wiring.Prelude (okValue)
variable {build : SwitchBuilders} {reg points : List Datum} {arg result₀ : Datum}
open Parents (Locals)
variable {cols coeffs : List Datum} {m : Heap} {proof : Datum}
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {gateCols matrix : List Datum} {b : Bool} {ver : Entry} {pAddr : Addr}
def FoldSite.lookupTail (fs : FoldSite) := [fs.mapLookup,fs.branchLookup,fs.tagLookup]

theorem FoldSite.lookup_copied (walk : Walk lib fs.parent fs.lookupTail mem after)
    (copy : Transition lib fs.parent fs.copyLookup after post)
    (ok : mem (.localSlot fs.lookupReturnSlot) = okValue 207 (.vector points)) :
    post (.localSlot fs.lookupPoints) = .vector points := by
  obtain ⟨m,send,walk⟩ := walk.uncons
  obtain ⟨t,branch,rest⟩ := walk.uncons
  have mapped : m (.localSlot (fs.lookupReturnSlot - 1)) = okValue (fs.flowLookup + 1) (.vector points) := by
    apply send.observed
    intro x fuel depth
    rw [←overwrite ok]
    cases fs <;> rfl
  have passed : t (.localSlot (fs.lookupReturnSlot - 2)) = okValue fs.flowLookup (.vector points) := by
    apply branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases fs <;> rfl
  have tag : after (.localSlot (fs.lookupReturnSlot - 2)) = okValue fs.flowLookup (.vector points) := by
    apply rest.single.observed
    intro x fuel depth
    rw [←overwrite passed]
    cases fs <;> rfl
  apply copy.observed
  intro x fuel depth
  rw [←overwrite tag]
  cases fs <;> rfl

theorem FoldSite.lookup_returned
    (visit : VisitedFrame lib pick entry fuel depth fs.parent x mem xs post ans y a ps)
    (seen : Occurs ps fs.stackLookup p) (event : p.event = some ev)
    (ret : ev.answer.value = okValue 207 (.vector points))
    (used : Occurs ps fs.copyLookup r) :
    r.after (.localSlot fs.lookupPoints) = .vector points := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have cert := fs.lookup_paths
  obtain ⟨e,hit,walk⟩ := used.segment (src := fs.mapLookup) (pcs := fs.lookupTail)
    run cert.1 top (by cases fs <;> rfl)
  obtain ⟨u,old,taken,_⟩ := hit.previous (j := fs.stackLookup)
    run cert.1 top (by cases fs <;> decide) (by cases fs <;> rfl)
  cases unique_occurrence cert.2 top run seen old
  have wrote := child_receipt (seen.valid run) seen.pc event
    (k := stackFrame fs.main) (d := fs.lookupReturnSlot) (by cases fs <;> rfl)
  exact lookup_copied walk (used.move run) (taken ▸ wrote.trans ret)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDirectRequest

@[expose] public section
/-! Reconstruct the arguments of the direct verifier from either parent execution. -/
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
theorem ProductSource.direct_operands
    (src₀ : ProductSource lib pick entry (productSite b) packet 1 num width build₀)
    (calls : DirectProductMethods lib b build₀)
    (stored : InHeaderPacket packet (directAddr b entry.api) z)
    (visit : VisitedFrame lib pick entry fuel depth (role b .direct16) x mem xs post ans y a ps)
    (called : Occurs ps (directAt b) p) (event : p.event = some ev) :
    ∃ ℓ id sh, build₀ num width (productSite b).arity = some sh ∧
      DirectRequest b entry.api ℓ id sh z ev.taken ev.request.values := by
  have run := visit.2.2.2
  have top := visit.2.1.top
  have prior := called.prefix_run run
  obtain ⟨_,sent⟩ := prepared_at (called.valid run) called.pc event
  cases b with
  | true =>
    obtain ⟨_,seen,steps⟩ := prior.segment (srcPC := 139) (pcs := [139,141,143])
      direct_paths.1 top rfl
    obtain ⟨_,first,steps⟩ := steps.uncons
    obtain ⟨_,make,rest⟩ := steps.uncons
    obtain ⟨_,_,_,ctx⟩ := src₀.direct_context (b := true) stored visit.1 seen
    have ready := ctx.read_variables calls first
    obtain ⟨_,built,args⟩ := ready.construct calls (ready.columns rfl) make
    obtain ⟨current,layout⟩ := args.borrowed calls rest.single
    exact ⟨_,_,_,built,current.request layout sent⟩
  | false =>
    obtain ⟨_,seen,steps⟩ := prior.segment (srcPC := 146) (pcs := [146,148,150,151])
      direct_paths.2.1 top rfl
    obtain ⟨_,first,steps⟩ := steps.uncons
    obtain ⟨_,second,steps⟩ := steps.uncons
    obtain ⟨_,make,rest⟩ := steps.uncons
    obtain ⟨_,_,_,ctx⟩ := src₀.direct_context (b := false) stored visit.1 seen
    obtain ⟨ready,dim⟩ := (ctx.read_variables calls first).read_width calls second
    obtain ⟨_,built,args⟩ := ready.construct calls dim make
    obtain ⟨current,layout⟩ := args.borrowed calls rest.single
    exact ⟨_,_,_,built,current.request layout sent⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshAssemblyKeys

@[expose] public section
/-! Prove that all displayed columns and points survive to the assembler invocation. -/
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
def FoldSite.remaining (fs : FoldSite) : List Nat := if fs.main then [fs.extra] else []

def FoldSite.readPath (fs : FoldSite) := fs.readCoeffs :: fs.readKeys :: fs.readValues :: fs.remaining

theorem ColumnsReady.saved (ready : ColumnsReady fs ptr k points cols coeffs mem)
    (keep : SavedSlots fs.loadedSlots mem after) :
    ColumnsReady fs ptr k points cols coeffs after :=
  ⟨ready.inputs.saved (keep.thin (by simp [FoldSite.loadedSlots])),
    ready.outer,(keep.load (outer_column ready.outer 2)).trans ready.coeffsAt,
    (keep.load (outer_column ready.outer 1)).trans ready.keysAt,
    (keep.slot_eq List.mem_cons_self).trans ready.coeffsRef,
    (keep.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans ready.keysRef⟩

theorem ColumnsReady.finish (ready : ColumnsReady fs ptr k points cols coeffs mem)
    (calls : AssemblyCalls lib fs build) (path : Walk lib fs.parent fs.remaining mem after) :
    ColumnsReady fs ptr k points cols coeffs after := by
  unfold FoldSite.remaining at path
  split at path
  · rename_i main
    obtain ⟨_,_,sent⟩ := pure_step (d := fs.extrasSlot) (fn := 191) path.single (calls.empty main)
      (by cases fs <;> first | contradiction | rfl)
    exact ready.saved (sent.kept (by cases fs <;> first | contradiction | rfl)
      (by cases fs <;> decide))
  cases path
  exact ready

theorem AssemblyStart.loaded
    (ready : AssemblyStart fs api ℓ k points (foldCell proofs (.vector cols) (.vector coeffs)) mem)
    (calls : AssemblyCalls lib fs build) (path : Walk lib fs.parent fs.readPath mem after) :
    ColumnsReady fs (fs.proofAddr api ℓ) k points cols coeffs after := by
  obtain ⟨_,first,path⟩ := path.uncons
  obtain ⟨_,second,path⟩ := path.uncons
  obtain ⟨_,third,rest⟩ := path.uncons
  have part := (ready.coefficients calls first).key_columns calls second
  exact (part.loaded calls third).finish calls rest

theorem read_column_vector (cell : ptr.load mem = some (.vector rows)) :
    readVector mem (endView ptr rows) = some (.vector rows) := by
  simp only [readVector,endView,borrowSlice,Addr.load,cell,Datum.elements,
    Option.bind_eq_bind,Option.bind_some,ite_true,le_refl,List.take_length,Option.map_some]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

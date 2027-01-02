module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateSourceAdaptBridge

@[expose] public section
/-! Recover the ordered general statements passed by the NAND conversion, including the original count. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare resolve)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcEffects (base destination follow store_away Path Change effects)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace root_eq)
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 44000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Before mutableAt)
open Loop.Wiring (Kept)
open Loop.Wiring.Prelude (Transition Walk)
open Loop.Wiring.Scratch (locals_kept args_kept allowed writable operation write_kept)
open Loop (overwrite)
variable {S : Type} {i j k l d n fuel depth idx : Nat} {lib : Imports S}
    {x y : S} {mem post after mid src dst current taken : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {bb : BasicBlock} {req : Request}
    {keep : List Nat} {code : End} {loans : List Path} {cs : List Change} {inv : Invocation}
    {loc : Root} {ptr : Addr} {r : Datum}
variable {pc : Option Nat} {event : Option Receipt} {written : Heap} {hold : List Nat}
open Parents (apart readPart)
open Loop (Incoming uniqueFrom)
variable {wkr : Nat} {val : Datum} {off len transcript : Nat}
    {tail : List Datum} {pcs : List Nat} {origin : Heap}
variable {srcPC target : Nat}
open HayateRustUllbc renaming Operand → RustOperand, Step → RustStep
open HayateRustUllbcBranchReads (present)
open Parents (localPointer)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open HayateRustVerifiers (role)
variable {α : Type} {ops : List RustOperand} {rs : List Root} {reg : Nat} {site₀ : HeaderSite}
    {bucket : Heap} {pick : Decode α S} {entry : Input α S} {a : Call α}
    {packet : Datum} {api : Surface} {b : Bool} {fields₀ : HeaderData}
open Parents (Main Front)
open HayateRustUllbcEffects (base)
open Loop.Wiring (Outer)
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open WhirProofBytes (Index Vec)
variable {radix : Radix} {other : Other} {data : Bool → Vec (Vec Index)} {ℓ : Nat}
    {h : HeaderSite} {v : Entry} {rs₀ : List Datum} {tgt : Datum}
open Parents (Nested Sends ambient)
open HayateRustUllbcRelocate (map_eq)
open HayateRustMir (SiteRef)
open HayateRustSource (sourceBody count)
open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
open Loop.Wiring.Prelude (okValue)
open HayateRustUllbcEval (tagOrBits)
open NativeRootMessage (Digest)
variable {m₁ m₂ m₃ m₄ m₅ : Heap} {err : Datum} {vals : List Datum}
open Loop.Wiring (Wired)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop (quiet_frame producer)
open HayateRustUllbcStore (away)
open Loop.StdLib (iterator)
variable {addr p₀ : Addr} {start stop : S} {ps₀ : List (Passage S)}
    {fn : Nat} {w : Datum} {ts : List Digest} {c : Digest}
open Loop.Wiring renaming Kept → SavedSlots, Outer → OuterAddr
variable {f : PureFn}
open Parents (outer_push Existing Foreign walk_kept retain)
variable {solo pre : Bool} {m₀ : Heap} {startPC : Nat} {cells rows : List Datum}
    {p₁ p₂ p₃ : Addr} {ad : StatementAdapters}
open HayateRustUllbcMirror (Mirror)
open Parents (atCell)
variable {row obj₀ : Datum} {contents : List Datum}
variable {wire : Bool} {response : Conversion} {outputs : List Datum}
    {program : Datum} {vals₀ : List Datum}
def NandResponse (ad : StatementAdapters) (k : Nat) (cells outputs : List Datum) :=
  ∀ m (args : List Datum) ptr rs,
    args[1]? = some (.pointer ptr (some k)) →
    GateValuesAt m (.pointer ptr (some k)) cells .batch →
    ad.nand m args = some (.ok rs) → rs = outputs

theorem converted_argument (adapts : Adapts lib ad) (safe : Foreign lib)
    (input₀ : GateArgument .batch mem k cells)
    (convert : NandResponse ad k cells outputs) (fixed : GatesFixed outputs)
    (step : Nested lib 3 12 4 mem after) : GateArgument .general17 after k outputs := by
  obtain ⟨endMem,prior,sent⟩ := step
  have walk := prior.v17_path
  rw [show Parents.nandPath = 0 :: ([2,4,5] ++ [8]) from rfl] at walk
  obtain ⟨_,first,rest⟩ := walk.uncons
  obtain ⟨_,control,final⟩ := rest.split
  obtain ⟨mid,t,args,body,saved,values,response⟩ :=
    adapts.convert.arguments (d := 8) (fn := 25) (keep := []) first rfl rfl
  obtain ⟨ptr,slot,read⟩ := input₀
  have input := body.slice (lo := 13) (dst := 10) (a := 981) (b := 958) (c := 533) (e := 2635)
    slot rfl rfl
  have arg₀ := (values 1 10 rfl).trans (congrArg some input)
  obtain ⟨r,run,result⟩ := Option.map_eq_some_iff.mp response
  obtain ⟨rs,rfl,m,_,store,copy,passed⟩ := borrow_result false safe adapts control
    final.single sent result.symm
  have exact₀ := convert t args _ _ arg₀ (read t saved) run
  have size := ad.nandRows _ _ _ run
  simp only [nandWidth,arg₀,Option.bind_eq_bind,Option.bind_some] at size
  subst outputs
  rw [Option.some.inj size]
  exact GateArgument.mirrored (ptr := .root (.localSlot 6))
    (v := .general17) (borrowed_data store) copy fixed passed

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

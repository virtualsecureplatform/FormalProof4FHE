module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderAtomsTags

@[expose] public section
/-! Reduce the serializer read to the setup, proof, count, context and normalized statements. -/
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
open Wire (Bytes)
variable {bs : Bytes} {ds vals : List Datum}

def ContextField (bucket taken : Heap) (f : HeaderData) : HeaderSite → Prop
  | .direct => HeaderValue bucket taken 110 (f.contexts true)
  | .fused => HeaderValue bucket taken 158 (f.contexts true)
  | .prefixed => HeaderValue bucket taken 179 (f.contexts true)
  | .single => HeaderValue bucket taken 61 (f.contexts false)
  | .batched => HeaderValue bucket taken 230 (f.contexts false)

def NormalField (bucket taken : Heap) (f : HeaderData) : HeaderSite → Prop
  | .direct => HeaderValue bucket taken 118 (f.statements.headD .vacant)
  | .fused => HeaderValue bucket taken 166 (.vector f.statements)
  | .prefixed => HeaderValue bucket taken 187 (.vector f.statements)
  | .single =>
    HeaderValue bucket taken 62 (f.endpoints.headD .vacant) ∧
    HeaderValue bucket taken 63 (f.masks.headD .vacant) ∧
    HeaderValue bucket taken 64 (f.bodies.headD .vacant)
  | .batched =>
    HeaderValue bucket taken 231 (.vector f.endpoints) ∧
    HeaderValue bucket taken 232 (.vector f.masks) ∧
    HeaderValue bucket taken 233 (.vector f.bodies)

def HeaderInputs (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (h : HeaderSite) (f : HeaderData) :=
  ∀ mem bucket taken, ReachedTuple lib pick entry h mem bucket taken →
    ContextField bucket taken f h ∧ NormalField bucket taken f h

theorem IssuedFields.tuple (issued : IssuedFields h bucket taken)
    (key : SetupField bucket taken fields₀.key h) (num : CountField bucket fields₀.count h)
    (pack : PacketFields bucket taken fields₀ h)
    (ctx : ContextField bucket taken fields₀ h)
    (norm : NormalField bucket taken fields₀ h) :
    ReadTuple h bucket taken fields₀ := by
  cases h
  case direct =>
    obtain ⟨ver,deg⟩ := issued.direct_tags
    rw [SetupField] at key
    rw [ContextField] at ctx
    rw [NormalField] at norm
    rw [PacketFields] at pack
    obtain ⟨c,a,e⟩ := pack
    unfold HeaderValue at key ctx norm c a e
    simp only [ReadTuple,HeaderSite.layout,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,ver,deg,key,ctx,norm,c,a,e]
    rfl
  case fused =>
    obtain ⟨ver,deg⟩ := issued.fused_tags
    rw [CountField] at num
    rw [SetupField] at key
    rw [ContextField] at ctx
    rw [NormalField] at norm
    rw [PacketFields] at pack
    obtain ⟨c,a,l,e⟩ := pack
    unfold HeaderValue at key ctx norm c a l e
    simp only [ReadTuple,HeaderSite.layout,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,ver,deg,num,key,ctx,norm,c,a,l,e]
    rfl
  case prefixed =>
    obtain ⟨ver,deg⟩ := issued.prefixed_tags
    rw [CountField] at num
    rw [SetupField] at key
    rw [ContextField] at ctx
    rw [NormalField] at norm
    rw [PacketFields] at pack
    obtain ⟨c,l,e⟩ := pack
    unfold HeaderValue at key ctx norm c l e
    simp only [ReadTuple,HeaderSite.layout,List.map_cons,List.map_nil,
      List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,ver,deg,num,key,ctx,norm,c,l,e]
    rfl
  case single =>
    have deg := issued.single_tags
    rw [SetupField] at key
    rw [ContextField] at ctx
    rw [NormalField] at norm
    rw [PacketFields] at pack
    obtain ⟨endpoint,mask₀,body⟩ := norm
    rename' pack => c
    unfold HeaderValue at key ctx endpoint mask₀ body c
    simp only [ReadTuple,HeaderSite.layout,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,deg,key,ctx,endpoint,mask₀,body,c]
    rfl
  case batched =>
    have deg := issued.batched_tags
    rw [CountField] at num
    rw [SetupField] at key
    rw [ContextField] at ctx
    rw [NormalField] at norm
    rw [PacketFields] at pack
    obtain ⟨endpoint,mask₀,body⟩ := norm
    obtain ⟨c,l⟩ := pack
    unfold HeaderValue at key ctx endpoint mask₀ body c l
    simp only [ReadTuple,HeaderSite.layout,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,List.mapM_cons,List.mapM_nil,Option.bind_eq_bind,
      Option.bind_some,deg,num,key,ctx,endpoint,mask₀,body,c,l]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

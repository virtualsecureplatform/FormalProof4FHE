module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderWireSession

@[expose] public section
/-! Identify every operand of a tuple of moved locals and copied protocol constants. -/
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

def tupleMoves : List RustOperand → List Root → Bool
  | [],[] => true
  | .move (.slot d _) :: ops,.localSlot e :: rs =>
    d == e && decide (Root.localSlot d ∉ rs) && tupleMoves ops rs
  | .copy (.global d _) :: ops,.global e :: rs => d == e && tupleMoves ops rs
  | _,_ => false

theorem move_roots (run : takeAll mem ops = some (xs,after))
    (cert : tupleMoves ops rs = true) : xs = rs.map mem := by
  induction ops generalizing mem xs rs with
  | nil =>
    cases rs <;> try contradiction
    cases run
    rfl
  | cons op ops ih =>
    obtain ⟨v,next,vs,h,rest,rfl⟩ := HayateRustUllbcMove.cons run
    have read := HayateRustUllbcMove.original h
    unfold tupleMoves at cert
    split at cert <;> try contradiction
    · rename_i d ty restOps e rs eq
      cases eq
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at cert
      obtain ⟨⟨rfl,safe⟩,more⟩ := cert
      change (mem (.localSlot d)).present = some v at read
      have saved : next = replace mem (.localSlot d) .vacant := by
        rw [HayateRustUllbcMove.take] at h
        obtain ⟨z,_,got⟩ := Option.bind_eq_some_iff.mp h
        cases got
        rfl
      rw [List.map_cons,present read,ih rest more,saved]
      apply congrArg (v :: ·)
      refine List.map_congr_left (fun r hr => ?_)
      exact ite_eq_right (show r ≠ .localSlot d by rintro rfl; exact safe hr)
    rename_i d ty restOps e rs eq
    cases eq
    obtain ⟨same,more⟩ := Bool.and_eq_true_iff.mp cert
    obtain rfl := beq_iff_eq.mp same
    change (mem (.global d)).present = some v at read
    rw [List.map_cons,present read,ih rest more,(HayateRustUllbcMove.copied h).1]

def packedRoots (d : Nat) (rs : List Root) : List RustStep → Bool
  | [.assign (.slot e _) (.aggregate .tuple ops)] => d == e && tupleMoves ops rs
  | _ => false

theorem packed_roots {body : List RustStep} (run : localSteps body mem = some after)
    (cert : packedRoots d rs body = true) :
    after (.localSlot d) = .tuple (rs.map mem) := by
  unfold packedRoots at cert
  split at cert <;> try contradiction
  obtain ⟨eq,slots⟩ := Bool.and_eq_true_iff.mp cert
  obtain rfl := beq_iff_eq.mp eq
  rw [localSteps] at run
  obtain ⟨m,assigned,last⟩ := Option.bind_eq_some_iff.mp run
  cases last
  rw [step] at assigned
  obtain ⟨⟨v,t⟩,tuple,write⟩ := Option.bind_eq_some_iff.mp assigned
  rw [evaluate] at tuple
  obtain ⟨⟨args,endMem⟩,got,formed⟩ := Option.bind_eq_some_iff.mp tuple
  have read := move_roots got slots
  cases formed
  cases write
  rw [root_eq,read]

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

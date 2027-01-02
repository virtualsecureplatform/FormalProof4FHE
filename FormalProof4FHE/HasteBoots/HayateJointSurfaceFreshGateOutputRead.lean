module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshGateOutputBatch

@[expose] public section
/-! Read a scalar, a slice or a slice of slices through a relocated Rust heap. -/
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
open HayateRustSchedule (branch)
open HayateLocations (Version)
open HayateStatementWords (Gate)
open WhirMultiProof (Raw)
variable {ver : Version} {gs : List (Gate ver)} {a₁ a₂ b₁ b₂ : Datum}
    {os bs : List Datum} {key₀ : HeaderData}
open HayateRustUllbcMirror (Mirror)
variable {row obj₀ : Datum} {contents views : List Datum}
inductive ColumnMode where
  | word | vector | nested

def readVector (m : Heap) (r : Datum) := (borrowSlice m r).map Datum.vector

def readColumn : ColumnMode → Heap → Datum → Option Datum
  | .word,_,r => some r
  | .vector,m,r => readVector m r
  | .nested,m,r => do
    let refs ← borrowSlice m r
    return .vector (← refs.mapM (readVector m))

theorem borrowed_relocate (copy : Mirror mem after) (view : borrowSlice mem r = some rows) :
    borrowSlice after (value push r) = some (rows.map (value push)) := by
  cases r <;> try contradiction
  rename_i ptr width
  cases width with
  | none => contradiction
  | some n =>
    rw [borrowSlice] at view
    obtain ⟨data,load,eq⟩ := Option.bind_eq_some_iff.mp view
    cases data <;> try contradiction
    cases eq
    have got := copy.load (ptr.slice n)
    rw [load] at got
    simp only [migrate,Option.map_some,value,map_eq] at got
    rw [value,borrowSlice,got]
    rfl

theorem readVector_relocate (copy : Mirror mem after)
    (view : readVector mem r = some row) :
    readVector after (value push r) = some (value push row) := by
  obtain ⟨xs,read,eq⟩ := Option.map_eq_some_iff.mp view
  subst row
  rw [readVector,borrowed_relocate copy read,Option.map_some,value,map_eq]

theorem nested_relocate (copy : Mirror mem after)
    (view : views.mapM (readVector mem) = some rows) :
    (views.map (value push)).mapM (readVector after) = some (rows.map (value push)) := by
  induction views generalizing rows with
  | nil => cases view; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at view
    obtain ⟨y,first,rest⟩ := Option.bind_eq_some_iff.mp view
    obtain ⟨ys,more,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    rw [List.map_cons,List.mapM_cons,readVector_relocate copy first,ih more]
    rfl

theorem column_relocate {mode : ColumnMode} (copy : Mirror mem after)
    (view : readColumn mode mem r = some obj₀) :
    readColumn mode after (value push r) = some (value push obj₀) := by
  cases mode with
  | word => cases view; rfl
  | vector => exact readVector_relocate copy view
  | nested =>
    rw [readColumn] at view
    obtain ⟨xs,src,rest⟩ := Option.bind_eq_some_iff.mp view
    obtain ⟨ys,rows,eq⟩ := Option.bind_eq_some_iff.mp rest
    cases eq
    simp only [readColumn,borrowed_relocate copy src,Option.bind_eq_bind,
      Option.bind_some,nested_relocate copy rows,value,map_eq]
    rfl

theorem vector_view (read : ptr.load mem = some (.vector rows)) :
    borrowSlice mem (.pointer ptr (some rows.length)) = some rows := by
  simp only [borrowSlice,Addr.load,read,Option.bind_eq_bind,Option.bind_some,
    Datum.elements,le_refl,ite_true,List.take_length]

theorem read_views (src : ptr.load mem = some (.vector rows))
    (slices : Parents.asSlices ptr 0 rows = some views) :
    views.mapM (readVector mem) = some rows := by
  have each : ∀ (n : Nat) r, rows[n]? = some r →
      ∃ view, views[n]? = some view ∧ readVector mem view = some r := by
    intro n r h
    obtain ⟨row,rfl,found⟩ := Parents.asSlices_row slices h
    rw [Nat.zero_add] at found
    have item : (ptr.element n).load mem = some (.vector row) := by
      rw [Addr.load,src]
      simp only [Option.bind_eq_bind,Option.bind_some,Datum.elements,h]
      rfl
    exact ⟨_,found,congrArg (Option.map Datum.vector) (vector_view item)⟩
  have len := Parents.asSlices_length slices
  clear slices src
  induction rows generalizing views with
  | nil => cases views <;> first | rfl | contradiction
  | cons x xs ih =>
    cases views with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨_,h,read⟩ := each 0 x rfl
      cases h
      have more := ih (views := ys) (fun n _ a => each (n+1) _ a) (Nat.succ.inj len)
      rw [List.mapM_cons,read,more]
      rfl

theorem nested_view (ref : addr.load mem = some (.vector views))
    (src : ptr.load mem = some (.vector rows)) (slices : Parents.asSlices ptr 0 rows = some views) :
    readColumn .nested mem (.pointer addr (some views.length)) = some (.vector rows) := by
  rw [readColumn,vector_view ref]
  simp only [Option.bind_eq_bind,Option.bind_some,read_views src slices]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

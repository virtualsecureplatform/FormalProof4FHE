module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDigitsPath

@[expose] public section
/-! Link each table borrowed by the query and by the check to the same checked response. -/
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
variable {mode : ColumnMode} {ref₀ : Datum} {slot₀ : Nat}
open Parents (slice_received vec_received asSlices reborrow Slicing)
variable {sTy rTy mTy tTy : Nat}
variable {tab : Datum} {table₀ : Datum}
variable {dims : Dimensions} {u : TableResult}
variable {acc mask : List Datum} {body : Raw} {live : tab.present = some tab}
open Loop.Wiring.Prelude (keyConfig)
variable {test : DigitTest} {qr ds : Datum} {qs digits : List Datum}
    {m₆ m₇ m₈ : Heap} {q₀ : Datum} {passed : Bool}
theorem Storage.single_early (safe : Storage lib) (start : KeyFrame true k origin)
    (seen : Before lib 19 23 origin mem) : HasTranscript mem := by
  have live : LiveKey true origin mem := by
    apply frame_inside seen (by decide) digits_guard.1 (by decide) (by decide)
      (fun _ _ => safe.single_initial start)
    intro j m m' use prior tr old
    obtain ⟨_,ref⟩ := old.transcript start
    exact old.saved (safe.guarded_step rfl tr (List.all_eq_true.mp digits_guard.2 _ use)
      (single_loans safe prior ref)) (by decide) (by decide) (by decide)
  exact live.transcript start

theorem CipherColumns.direct_retained (cols : CipherColumns true origin fields₀)
    (start : KeyFrame true k origin) (methods : DirectMethods lib dims) (safe : Storage lib)
    (seen : Before lib 19 j origin mem) (pc : inInterval beforeDirectCheck 105 j = true) :
    Constructed dims true fields₀ (mem (.localSlot 12)) := by
  have inv : HasTranscript mem ∧ Constructed dims true fields₀ (mem (.localSlot 12)) := by
    apply frame_inside seen pc direct_check_path.1 (by decide) rfl
    · intro m m' prior tr
      obtain ⟨id,ref⟩ := safe.single_early start prior
      obtain ⟨_,_,_,data⟩ := cols.single_data
      have built := (cols.single_cells data prior methods.normalize safe).2
      have kept := safe.step (keep := [1,12]) rfl tr (by decide +kernel)
      rw [kept.slot (d := 12) (by decide)]
      exact ⟨⟨id,(kept.slot (by decide)).trans ref⟩,built⟩
    intro l m m' use prior tr old
    obtain ⟨⟨id,ref⟩,built⟩ := old
    have kept := safe.guarded_step rfl tr (List.all_eq_true.mp direct_check_path.2 _ use)
      (single_loans safe prior ref)
    rw [kept.slot (d := 12) (by decide)]
    exact ⟨⟨id,(kept.slot (by decide)).trans ref⟩,built⟩
  exact inv.2

def TableReference (dims : Dimensions) (g : HeaderData) (m : Heap) :=
  ∃ tab, Constructed dims false g tab ∧
    m (.localSlot 76) = storedBatch g tab ∧ m (.localSlot 91) = batchReference 3

theorem CipherColumns.batch_retained (cols : CipherColumns false origin fields₀)
    (start : KeyFrame false k origin) (std : PreludeMethods lib radix other)
    (read : ReadOnlyAt lib 19 38 (keyRadix radix))
    (check : ChecksBatch other dims) (safe : Storage lib)
    (seen : Before lib 20 j origin mem) (pc : inInterval beforeBatchCheck 141 j = true) :
    TableReference dims fields₀ mem := by
  apply frame_inside (P := TableReference dims fields₀) seen pc batch_check_path.1 (by decide) rfl
  · intro m m' prior tr
    obtain ⟨t,made,slot⟩ := checked_batch cols std check prior
    obtain ⟨mid,ops,held⟩ := safe.transfer (keep := [76,91]) rfl tr (by decide +kernel)
    have keep := ops.kept (keep := [76]) (by decide +kernel)
    have ref : mid (.localSlot 91) = batchReference 3 :=
      ops.set (idx := 2) (len := 9) rfl (fun _ => rfl)
    exact ⟨t,made,(held.slot (by decide)).trans ((keep.slot_eq List.mem_cons_self).trans slot),
      (held.slot (by decide)).trans ref⟩
  intro l m m' use prior tr old
  obtain ⟨t,made,slot,ref⟩ := old
  have live := safe.key_live start std read prior (List.all_eq_true.mp batch_check_path.2.2 _ use)
  obtain ⟨_,arg⟩ := live.transcript start
  have kept := safe.guarded_step rfl tr (List.all_eq_true.mp batch_check_path.2.1 _ use)
    (batch_loans safe prior arg (by decide))
  exact ⟨t,made,(kept.slot (by decide)).trans slot,(kept.slot (by decide)).trans ref⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWriteback
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSynchronize

@[expose] public section
/-!
# Recover the final value of every mutable borrow after applying a private reply
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcReturnHeap

open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbc (Field)
open HayateRustUllbcFrame (Image)
open HayateRustUllbcRawImage (loadFrame)
open HayateRustSource (sourceBody)
open HayateRustUllbcStore (store replace rebuild)
open HayateRustUllbcRelocate
open HayateRustUllbcEscape (exportValue export_iff)
open HayateRustUllbcHeap (textBytes)
open HayateRustUllbcMirror (Mirror fields elements)
open HayateRustUllbcMirror (present target)
open HayateRustUllbcEffects (Path Change follow effects destination)
open HayateRustUllbcRebaseStore (overlay mirrors write)
open HayateRustSource (mutablePaths count)
open HayateRustUllbcCall (Reply)
open HayateRustUllbcEffects (apply)
open HayateRustUllbcSubplace (Usable)
open HayateRustUllbcSynchronize (synchronized loaded)
open HayateRustUllbcStore (load_store)
open HayateRustUllbcRebaseEffects (later)
open HayateRustUllbcWriteback
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {r q : Root} {a : Address} {v w : Datum} {values : List Datum}
    {m n i j k : Nat} {before mem after : Heap} {form : Field}
variable {p : Path} {change : Change} {changes : List Change} {inner : Heap}
variable {ps : List Path} {ans : Reply} {final : Heap}
def Agrees (mem final : Heap) (a : Address) : Prop :=
  Usable (address push a) ∧
    (address push a).load (overlay mem final) = (address push a).load final

theorem copied (wrote : store mem a v = some after)
    (read : (address push a).load final = some (value push v)) :
    Agrees after final a ∧ ∀ b, Agrees mem final b → Agrees after final b := by
  have step := write (mirrors mem final) a v
  rw [wrote,Option.map_some,later] at step
  have usable := Usable.written step
  exact ⟨⟨usable,(load_store step).trans ((loaded usable read).trans read.symm)⟩,
    fun _ h => ⟨h.1,synchronized h.1 step read h.2⟩⟩

theorem sweep (updates : Updates before values final ps changes)
    (run : changes.foldlM (apply before values) mem = some after) :
    (∀ b, Agrees mem final b → Agrees after final b) ∧
    ∀ p ∈ ps, ∃ a, (follow before values p).bind Datum.target = some a ∧
      Agrees after final a ∧ ∃ v, (address push a).load final = some (value push v) := by
  induction updates generalizing mem with
  | nil =>
    cases run
    exact ⟨fun _ h => h,by simp⟩
  | @cons p c ps cs head _ ih =>
    rw [List.foldlM_cons] at run
    obtain ⟨mid,step,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨a,v,ref,read,rfl⟩ := head
    rw [apply,destination,ref] at step
    obtain ⟨first,keep⟩ := copied (show store mem a v = some mid from step) read
    obtain ⟨keepLater,rest⟩ := ih rest
    refine ⟨fun b h => keepLater b (keep b h),?_⟩
    intro q h
    rcases List.mem_cons.mp h with rfl | tail
    · exact ⟨a,ref,keepLater a first,v,read⟩
    · exact rest q tail

/-- After applying the reply, the original addresses of *all*
    mutable arguments contain the values read in the returning callee.
    The caller still has to write the call's destination. -/
theorem exact_writeback (returned : reply i mem values final = some ans)
    (ok : effects mem values ans.changes = some after) :
    (final (.localSlot 0)).present = some (value push ans.value) ∧
    ∀ p ∈ paths i, ∃ a v, (follow mem values p).bind Datum.target = some a ∧
      a.load after = some v ∧ (address push a).load final = some (value push v) := by
  obtain ⟨result,updates⟩ := reply_iff.mp returned
  refine ⟨result,?_⟩
  intro p selected
  obtain ⟨a,ref,⟨_,eq⟩,v,h⟩ := (sweep updates ok).2 p selected
  rw [(mirrors after final).load] at eq
  cases got : a.load after with
  | none => rw [got,h] at eq; contradiction
  | some x =>
    rw [got,Option.map_some] at eq
    exact ⟨a,x,ref,got,eq.symm⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcReturnHeap

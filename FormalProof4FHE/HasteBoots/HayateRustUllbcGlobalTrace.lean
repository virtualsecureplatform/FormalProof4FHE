module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcImmutable

@[expose] public section
/-!
# Keep the same global image in every recorded heap
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGlobalTrace

open HayateRustUllbc (BasicBlock)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcPhases (Phase)
open HayateRustUllbcSchedule (clear release)
open HayateRustUllbcBlock (tick act)
open HayateRustUllbcCapture (Write Segment collect capture captured)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {g : Nat → Datum} {mem out : Heap} {lib : Service} {cleanup : Dispose}
    {ph : Phase} {phs : List Phase} {i : Nat} {bb : BasicBlock} {seg : Segment}
    {records : List Write}
def Contains (g : Nat → Datum) (mem : Heap) := ∀ i, mem (.global i) = g i

theorem clear_preserves (ok : Contains g mem) (ds : List Nat) : Contains g (clear mem ds) := by
  induction ds generalizing mem with
  | nil => exact ok
  | cons d ds ih => exact ih (mem := release mem d) ok
theorem tick_preserves (h : tick lib mem ph = some out) (ok : Contains g mem) :
    Contains g out := by
  rw [tick] at h
  have before := clear_preserves ok ph.dead
  cases row : ph.action <;> rw [row] at h
  case localStep st =>
    exact fun k => (HayateRustUllbcReadOnly.stepped h k).trans (before k)
  case invoke inv =>
    rw [act] at h
    obtain ⟨⟨v,after⟩,called,eq⟩ := Option.map_eq_some_iff.mp h
    subst out
    exact fun k => (HayateRustUllbcImmutable.invoked called k).trans (before k)
  all_goals cases h; exact before

def AtWrite (g : Nat → Datum) (w : Write) :=
  Contains g w.before ∧ Contains g w.after

theorem collect_preserves (h : collect lib phs mem = some (records,out)) (ok : Contains g mem) :
    Contains g out ∧ ∀ w ∈ records, AtWrite g w := by
  induction phs generalizing records mem with
  | nil =>
    cases h
    exact ⟨ok,fun _ h => by cases h⟩
  | cons p ps ih =>
    obtain ⟨after,xs,ran,rest,rfl⟩ := HayateRustUllbcCapture.first h
    have mid := tick_preserves ran ok
    obtain ⟨done,all⟩ := ih rest mid
    refine ⟨done,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | later
    · exact ⟨ok,mid⟩
    · exact all w later
structure Holds (g : Nat → Datum) (s : Segment) : Prop where
  writes : ∀ w ∈ s.writes, AtWrite g w
  last : Contains g s.last
  out : Contains g s.out

theorem preserved (h : capture lib cleanup i bb mem = some seg)
    (ok : Contains g mem) : Holds g seg := by
  obtain ⟨last,all⟩ := collect_preserves (captured h).1 ok
  have run : HayateRustUllbcBlock.run lib cleanup i bb mem = some (seg.next,seg.out) := by
    rw [← HayateRustUllbcCapture.erase,h]
    rfl
  exact ⟨all,last,fun k => (HayateRustUllbcImmutable.block run k).trans (ok k)⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGlobalTrace

module
public import FormalProof4FHE.HasteBoots.HayateJointBatchRows

@[expose] public section
/-! Sparse BatchFold checks over projected-code lists. Every
challenge protects the whole list, which may contain several possible
matrices before the answers to the opening are known. The bound covers
the inner and outer batched powers and all quadratic rounds. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateCandidates.Book (unionRisk union_count)
open HayateQuantumBatchFold
open HayateChecks (Log Safe draw)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace Batch

variable {i : Fin 6} {n d s m q w : ℕ} {a : Setup}

def book (a : Setup) (i : Fin 6) {n : ℕ} (y : Word i n) :=
  let list := candidatesAt liveRoots a i y
  if list.card ≤ 8 then list else ∅

theorem book_bound (a : Setup) (i : Fin 6) (y : Word i n) :
    (book a i y).card ≤ 8 := by
  unfold book
  dsimp only
  split <;> simp_all

variable (a : Setup) (y : Word i n) (p : Trace d s m n q w)

def risk (j : Fin (d+2)) :=
  unionRisk (book a i y) fun u =>
    loss j (mark j (p.read (Trace.rows (d := d) (tuple u)) j.val))

theorem count (j : Fin (d+2)) :
    (univ.filter (risk a y p j)).card ≤ 8 * degree m q w j :=
  (union_count _ _ _ (fun _ _ => HayateSparse.loss_count _ _)).trans
    (Nat.mul_le_mul_right _ (book_bound _ _ _))

theorem light (terms : m ≤ 320*1024+96) (queries : q ≤ 2^64) (width : w ≤ 8) (j : Fin (d+2)) :
    HayateCosts.light (draw (risk a y p j)) := by
  apply HayateCosts.field
  refine (count a y p j).trans ?_
  have := Nat.mul_le_mul queries width
  unfold HayateQuantumBatchFold.degree
  split_ifs <;> omega

def verified (log : Log) :=
  (∀ j, log (p.raw j) (draw (risk a y p j))) ∧ p.finalState.check

theorem recover {log : Log} (safe : Safe log) (pass : verified a y p log)
    {u : Matrix i n} (hu : u ∈ book a i y) (ok : p.openedAt (tuple u)) :
    p.valid (tuple u) := by
  intro j k
  by_contra ne
  let v := Trace.rows (d := d) (tuple u)
  have startBad : active 0 (start (p.packet v)) := by
    rw [HayateQuantumBatchFold.active,ite_eq_left rfl]
    exact ⟨j,k,sub_ne_zero.mpr ne⟩
  obtain ⟨l,hit⟩ := (verifier mark).first_loss HayateQuantumBatchFold.active mark (fun _ x => x) loss step_loss
    p.answers (start (p.packet v)) startBad (p.finish_at (tuple u) pass.2 ok) (fun _ => rfl)
  exact safe.scalar (pass.1 l) ⟨u,hu,hit⟩

variable (p : Trace (stage i).K.log2 s m n q w)

def PointMatches (x : Point i) := p.finalState.xs = List.ofFn x

theorem extract {log : Log} (good : Good liveRoots a) (role : i = 0 ∨ i = 2)
    (safe : Safe log) (pass : verified a y p log)
    {x : Point i} {z : Samples i Ext} {r : Answers i n}
    (point : PointMatches p x)
    (openOK : success liveRoots a i y (weights i x) p.opened z r) :
    ∃! u, u ∈ book a i y ∧ p.valid (tuple u) ∧ read (idx i) z (includeBase u) = r := by
  obtain ⟨u,only,_,values⟩ := openOK.1
  have mem : u ∈ compatible liveRoots a i y z r := by rw [only]; simp
  obtain ⟨near,read⟩ := mem_filter.mp mem
  have inBook : u ∈ book a i y := by
    simpa only [book,ite_eq_left (bound good role y)] using near
  have atPoint : p.openedAt (tuple u) := by
    intro j
    rw [show p.finalState.xs = List.ofFn x from point,eval]
    exact values j
  refine ⟨u,⟨inBook,recover a y p safe pass inBook atPoint,read⟩,?_⟩
  rintro v ⟨hv,_,eq⟩
  have valid : v ∈ compatible liveRoots a i y z r := by
    simp only [book,ite_eq_left (bound good role y)] at hv
    exact mem_filter.mpr ⟨hv,eq⟩
  rwa [only,mem_singleton] at valid

end Batch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

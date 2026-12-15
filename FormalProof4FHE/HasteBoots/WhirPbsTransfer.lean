module
public import FormalProof4FHE.HasteBoots.WhirPbsFrame
public import FormalProof4FHE.HasteBoots.WhirGateFrame

@[expose] public section
/-! Transfer an honest assignment through the compiler. A retained row
may use any base gate outside the exact set of overwritten slots. -/
namespace FormalProof4FHE.HasteBoots.WhirPbsTransfer
open WhirPbsAssignment (Assignment block index target pads gates Outside)
open WhirPbsRelation (circuit result)
open WhirRootRegistration (packets)
open WhirStageReader (check lift)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirGateCubic (Correct)
open WhirRadixRows (Valid)
noncomputable section

variable (v : Assignment) (a : Parent)

def original := circuit v.base a

theorem retained (i : Fin v.base.n) (h : ¬ ∃ t, index v a t = i) :
    (target v a).equations i = (original v a).equations i := by
  let p := packets v.base.reg a
  exact WhirPbsFrame.row p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right) (block v a) (v.room (WhirRootRegistration.root a)) i h

theorem untouched (j : Fin (v.base.m+1)) (h : ¬ ∃ p ∈ (block v a).mul, p.idx = j) :
    (target v a).gates j = (original v a).gates j := by
  let p := packets v.base.reg a
  exact WhirPbsFrame.gate p.job p.space (check _ p.left.payload) (check _ p.right.payload)
    (lift p.left) (lift p.right) (block v a) (v.room (WhirRootRegistration.root a)) j h

def Separate := ∀ i : Fin v.base.n, (¬ ∃ t, index v a t = i) →
  ∀ e ∈ ((original v a).equations i).gate, ∀ p ∈ (block v a).mul, e.1 / 4 ≠ p.idx.val

theorem preserved (sep : Separate v a) {g h : Memory}
    (old : Correct (original v a) (pads v a) g) (new : Correct (target v a) (pads v a) h)
    (i : Fin v.base.n) (free : ¬ ∃ t, index v a t = i) :
    ((target v a).equations i).value (pads v a) h =
      ((original v a).equations i).value (pads v a) g := by
  rw [retained v a i free]
  apply WhirGateFrame.unchanged new old _ ((original v a).gate i)
  intro e mem j hj
  apply untouched
  rintro ⟨p,hp,rfl⟩
  exact sep i free e mem p hp hj.symm

theorem extend (sep : Separate v a) {g : Memory} (base : Valid (original v a) (pads v a) g)
    (h : Memory) (ok : Correct (target v a) (pads v a) h) : Outside v a h := by
  intro i free
  rw [preserved v a sep base.2 ok i free]
  exact base.1 i

theorem compiled (sep : Separate v a) {g : Memory} (base : Valid (original v a) (pads v a) g) :
    Valid (target v a) (pads v a) (gates v a) ↔ v.claim.output = result v.claim := by
  rw [WhirPbsAssignment.constructed,and_iff_left (extend v a sep base (gates v a) (WhirPbsWord.correct _ _))]

/-- An allocation using the entire GKR prefix never touches a PBS slot. -/
theorem separated (prefixRows : ∀ i : Fin v.base.n, (¬ ∃ t, index v a t = i) →
    WhirStageWeights.Fits (WhirPbsPlacement.gateEnd (packets v.base.reg a).job * 4)
      ((original v a).equations i).gate) : Separate v a := by
  intro i free e mem p hp
  have bound := prefixRows i free e mem
  have start : WhirPbsPlacement.gateEnd (packets v.base.reg a).job ≤ p.idx.val :=
    (v.free (WhirRootRegistration.root a)).2 p hp
  omega

def Blank := ∀ t, (original v a).equations (index v a t) =
  (WhirAuxBuilder.constant (m := v.base.m) 0).row

/-- With unused rows, compilation preserves and reflects validity of
the original equations even if the original instance is unsatisfiable. -/
theorem equivalent (sep : Separate v a) (blank : Blank v a)
    {g : Memory} (old : Correct (original v a) (pads v a) g) :
    Valid (target v a) (pads v a) (gates v a) ↔
      v.claim.output = result v.claim ∧ Valid (original v a) (pads v a) g := by
  constructor
  · intro h
    refine ⟨((WhirPbsAssignment.constructed v a).mp h).1,?_,old⟩
    intro i
    by_cases inside : ∃ t, index v a t = i
    · obtain ⟨t,rfl⟩ := inside
      rw [blank t]
      exact WhirAuxBuilder.read_constant _ _ _
    · rw [← preserved v a sep old h.2 i inside]
      exact h.1 i
  · rintro ⟨right,base⟩
    exact (compiled v a sep base).mpr right

end
end FormalProof4FHE.HasteBoots.WhirPbsTransfer

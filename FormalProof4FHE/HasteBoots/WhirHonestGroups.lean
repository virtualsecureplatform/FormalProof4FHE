module
public import FormalProof4FHE.HasteBoots.WhirHonestLayout

@[expose] public section
/-! Recover the exact ordered group from the verifier's slots.
The digest comes from the full blocks before query selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGroups
open InputIndexedOracle
open NativeRootMessage (Digest)
open WhirGroupSlots (Row Table Blocks key Accepted selected)
open WhirHonestLayout (Layout info hash tree Distinct filled)
open WhirHonestBase (Committed)
noncomputable section

variable (l : Layout) (w : World) (ctx : Digest) (rows : Blocks)

theorem congruent {n m : ℕ} {f h : ℕ → Row} (len : m = n) (eq : ∀ i < n, h i = f i) :
    hash w ctx rows n f = hash w ctx rows m h := by
  subst m
  have same : (fun i (j : Fin n) => rows (h j.val) i) =
      (fun i (j : Fin n) => rows (f j.val) i) := by
    funext i j
    rw [eq j.val j.isLt]
  unfold WhirHonestLayout.hash
  rw [same]

theorem committed {t : Table} (ok : Accepted (info l w ctx rows) t) :
    Committed w ctx t rows (info l w ctx rows) := by
  intro k hk
  obtain ⟨i,rfl,len⟩ := WhirHonestSlots.source _ ok k hk
  rw [WhirGroupSlots.tree]
  refine congruent w ctx rows (f := l.order i)
    (h := WhirGroupSlots.member t (key (info l w ctx rows) i)) len.symm ?_
  intro j hj
  have h := selected _ ok (l.order i j)
  rw [WhirHonestLayout.member l w ctx rows i j hj] at h
  change WhirGroupSlots.member t _ (l.slot (l.order i j)).val = _ at h
  rw [l.atSlot i j hj] at h
  exact h

open WhirAuxFork (Parent)
open WhirHonestRound (commitments bindings)
open WhirForkCache (commits)
open WhirHonestPrepare (Roots)
open WhirGroupSlots (Info fill empty)

def attach (p : Parent) (d : Info) : Parent :=
  let roots := (commitments w ctx d).roots
  { p with fields := (p.fields.1,p.fields.2.1,p.fields.2.2.1,
    roots 0,roots 1,roots 2,roots 3) }

theorem attached (p : Parent) (d : Info) :
    commits ctx (attach w ctx p d) = commitments w ctx d := by
  have eq : (commits ctx (attach w ctx p d)).roots = (commitments w ctx d).roots := by
    funext i
    fin_cases i <;> rfl
  exact congrArg (WhirCacheAgreement.Commitments.mk ctx) eq

theorem roots (p : Parent) (d : Info) : Roots w d (commits ctx (attach w ctx p d)) := by
  rw [attached]
  exact bindings w ctx d

def derived (d : Info) := (fill d empty (List.ofFn id)).getD empty

theorem prepared (p : Parent) (good : Distinct l w ctx rows) :
    let d := info l w ctx rows
    let t := derived d
    let c := commits ctx (attach w ctx p d)
    Accepted d t ∧ Committed w ctx t rows d ∧
      WhirGroundQueries.answer (WhirProofProgram.prepare d c t.keys.length) w = some t := by
  obtain ⟨tab,h⟩ := (filled l w ctx rows).mpr good
  have eq : derived (info l w ctx rows) = tab := by rw [derived,h.1]; rfl
  have ok : Accepted (info l w ctx rows) (derived (info l w ctx rows)) := eq.symm ▸ h
  exact ⟨ok,committed l w ctx rows ok,(WhirHonestPrepare.prepared ..).mpr
    ⟨ok,rfl,roots w ctx p _⟩⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestGroups

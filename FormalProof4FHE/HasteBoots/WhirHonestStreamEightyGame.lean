module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEightyScope

@[expose] public section
/-! Classical preparation on the original oracle with adaptive stopping and a public row check. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEightyGame
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamRouting (program)
open WhirHonestStreamVerdict (loss)
open WhirHonestAdaptivePlan (cost)
open WhirHonestNonceScope (Early)
open WhirHonestWireTrees (Good)

variable {X : Type} (p : Program X) (s : Checked) (a : Advice) (l : Layout)
    (f : X → Roots → Fields s.design.c.index s.design.c.k) (i : X → Bool)

open WhirHonestStreamFrontRouting (route)
open WhirHonestStreamEightyScope (clear prune early replay)
open WhirHonestStreamEighty (sized valid)
open WhirSharedMachine (shared)
open scoped Classical

def rows (b : Checked) := b.design.c.rl ≤ 2^39 ∧ b.design.c.rr ≤ 2^39

def verify (x : X) := if rows s then audit (route s a l f i x) else .pure none

def submit := OracleProgram.bind p (verify s a l f i)

def permitted (w : World) := clear p w ∧ Good w p ∧ cost p w ≤ 2^42

theorem localBound :
    law {w | permitted p w ∧ w ∈ loss (submit p s a l f i)} ≤ 1 / 2^80 := by
  by_cases small : rows s
  · have size : sized s := (Nat.add_le_add small.1 small.2).trans (by decide)
    let x := value p (fun _ => 0)
    refine (measure_mono ?_).trans (WhirHonestStreamEighty.eligible (prune x p) s a l f i
      (early x p) size)
    rintro w ⟨⟨ok,good,le⟩,u,hit,bad⟩
    have same := replay x p w ok
    refine ⟨?_,?_,u,?_,bad⟩
    · unfold Good WhirLifetimeSearch.path
      rw [same]
      exact good
    · unfold cost
      rw [same]
      exact le
    · rw [submit,result,verify,ite_eq_left small] at hit
      rw [program,result,show value (prune x p) w = value p w from congrArg Prod.fst same]
      exact hit
  · refine (measure_mono (t := ∅) ?_).trans (by rw [measure_empty]; exact zero_le)
    rintro w ⟨_,u,hit,_⟩
    rw [submit,result,verify,ite_eq_right small] at hit
    exact (Option.some_ne_none u hit.symm).elim

theorem accepted (w : World) (u : Fixed)
    (hit : value (submit p s a l f i) w = some u) (safe : w ∉ loss (submit p s a l f i)) :
    valid u w := by
  have original := hit
  rw [submit,result,verify] at hit
  split at hit
  · have cert := WhirHonestStreamVerdict.certified _ u w hit (by
      rintro ⟨v,h,bad⟩
      cases Option.some.inj (hit.symm.trans h)
      exact safe ⟨_,original,bad⟩)
    refine ⟨cert,?_⟩
    obtain ⟨x,_,_,_,_,all⟩ := cert
    exact all u.claim (WhirPbsCase.registered (WhirPbsAssignment.request (WhirFixedAssignment.assignment u)) x)
  · exact (Option.some_ne_none u hit.symm).elim

theorem certificate :
    ∃ e : Set World, law e ≤ 1 / 2^80 ∧ ∀ w ∉ e, permitted p w → ∀ u,
      value (submit p s a l f i) w = some u → valid u w :=
  ⟨_,localBound p s a l f i,fun w out ok u hit =>
    accepted p s a l f i w u hit (fun bad => out ⟨ok,bad⟩)⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEightyGame

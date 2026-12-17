module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamSplitProgram

@[expose] public section
/-! Price shared prequeries against the actual audit selected by preparation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamSplitAudit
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

open WhirHonestStreamEightyGame (submit verify localBound)
open WhirHonestStreamEightyPublic (correct submitted)
open WhirHonestStreamSplitProgram (freeze eligible replay ordinary retained automatic)
open WhirHonestStreamSplitMass (mix overlap)
open WhirHonestStreamSplitLaw (budget average)
open WhirLifetimeSearch (path)

theorem stable (x : X) (w v : World)
    (eq : path (verify s a l f i x) w = path (verify s a l f i x) v) :
    w ∈ loss (verify s a l f i x) → v ∈ loss (verify s a l f i x) := by
  unfold verify at *
  by_cases small : WhirHonestStreamEightyGame.rows s <;> simp only [small,↓reduceIte] at eq ⊢
  · exact (WhirHonestStreamVerdict.determined _ w v eq).mp
  · rintro ⟨u,hit,_⟩
    cases hit

theorem independent (keep : Input → Prop) :
    budget keep p (eligible keep) (fun x => loss (verify s a l f i x)) ≤ 1 / 2^80 := by
  apply WhirHonestStreamSplitLaw.average
  intro ref
  refine (measure_mono ?_).trans (localBound (freeze keep ref p) s a l f i)
  rintro w ⟨ok,u,hit,no⟩
  refine ⟨WhirHonestStreamSplitProgram.permitted keep ref p w ok,u,?_,no⟩
  have eq := congrArg Prod.fst (replay keep ref p w)
  change value (freeze keep ref p) w = value p (mix keep ref w) at eq
  rw [submit,result,eq]
  exact hit

def count (keep : Input → Prop) (w : World) :=
  overlap keep (path p w) (path (verify s a l f i (value p w)) w)

theorem statement (keep : Input → Prop) (k : ℕ) :
    law {w | eligible keep (path p w) ∧ count p s a l f i keep w ≤ k ∧
      w ∈ loss (submit p s a l f i)} ≤ 256^k * (1 / 2^80) := by
  refine (measure_mono ?_).trans ((WhirHonestStreamSplitReplay.transfer keep p (eligible keep)
    (verify s a l f i) _ (stable s a l f i) k).trans
      (mul_le_mul' le_rfl (independent p s a l f i keep)))
  rintro w ⟨ok,le,u,hit,no⟩
  rw [submit,result] at hit
  exact ⟨ok,⟨u,hit,no⟩,le⟩

theorem falseAcceptance (bad : ¬ correct s) (keep : Input → Prop) (k : ℕ) :
    law {w | eligible keep (path p w) ∧ count p s a l f i keep w ≤ k ∧
      value (submit p s a l f i) w ≠ none} ≤ 256^k * (1 / 2^80) := by
  refine (measure_mono ?_).trans (statement p s a l f i keep k)
  rintro w ⟨ok,le,h⟩
  refine ⟨ok,le,?_⟩
  obtain ⟨u,hit⟩ := Option.ne_none_iff_exists'.mp h
  by_contra safe
  have truth := (WhirHonestStreamEightyGame.accepted p s a l f i w u hit safe).2
  rw [submitted p s a l f i w u hit] at truth
  exact bad truth

theorem disjoint (bad : ¬ correct s) :
    law {w | ((path p w).filter (retained ordinary)).length ≤ 2^42 ∧
      count p s a l f i ordinary w = 0 ∧ value (submit p s a l f i) w ≠ none} ≤ 1 / 2^80 := by
  have h := falseAcceptance p s a l f i bad ordinary 0
  rw [pow_zero,one_mul] at h
  refine (measure_mono ?_).trans h
  exact fun _ m => ⟨automatic _ m.1,m.2.1.le,m.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamSplitAudit

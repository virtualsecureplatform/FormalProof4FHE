module
public import FormalProof4FHE.HasteBoots.WhirHonestScalarSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestWireRisk

@[expose] public section
/-! Apply both sets of scalar tests to the same joint history and selected job. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestScalarSelection
open WhirHonestScalarSchedule (Checks)
open WhirHonestAdaptiveVerifier (program)
open WhirHonestAdaptiveWire (select)
open WhirHonestOuterRun (core)
open WhirLifetimeSearch (path)
open WhirProbeRound (total)
open OracleProgram (Program)
open WhirMainStages (bits)
open WhirHonestQueryState (base)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)

open WhirHonestQuerySchedule (Job)
open WhirHonestQueryPhases (read)
open WhirHonestQueryState (collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirGroundQueries (answer)

noncomputable section

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)
    (prog : WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))

def Tests (z : Job u × World) (w : World) :=
  let c := u.base
  Checks c.d c.lc (bits c.pow18) c.x (base u z).base.l prog w ∧
  Checks c.d c.rc (bits c.pow18) c.y (base u z).base.z prog w

theorem both {X : Type} (pre : Program X)
    (branch : X → WhirForkExecution.Check (WhirForkVerifier.Result u.base.k))
    (sel : X → Job u × World) (guard : WhirHonestNonceScope.Guarded pre) :
    ∃ e : Set World, law e ≤ total u.base.budget + total u.base.budget ∧
      ∀ w ∉ e, (path pre w).length ≤ u.base.budget →
        Tests u (OracleProgram.bind pre branch) (sel (answer pre w)) w := by
  let c := u.base
  obtain ⟨a,sa,ha⟩ := WhirHonestScalarSchedule.all (m := fun x => (base u (sel x)).base.pl) (n := fun x => (base u (sel x)).base.rl) pre branch c.d c.lc (bits c.pow18) c.x
    (fun x => (base u (sel x)).base.l) guard
  obtain ⟨b,sb,hb⟩ := WhirHonestScalarSchedule.all (m := fun x => (base u (sel x)).base.pk) (n := fun x => (base u (sel x)).base.rr) pre branch c.d c.rc (bits c.pow18) c.y
    (fun x => (base u (sel x)).base.z) guard
  exact ⟨a ∪ b,(measure_union_le _ _).trans (add_le_add sa sb),fun w out le =>
    ⟨ha w (fun h => out (.inl h)) le,hb w (fun h => out (.inr h)) le⟩⟩

variable (hl : 0 < u.base.gl) (hr : 0 < u.base.gr)

def OnPrefix (pre : Program WhirHonestQueryState.State) (w : World) :=
  let _ := u.base.nz
  let joint := program u.base.pow18 u.base.d u.base.ctx u.base.budget pre
    (select u recipes space fields hl hr)
  Tests u joint (read u recipes space fields (answer pre w).1) w

private theorem protect (pre : Program WhirHonestQueryState.State)
    (guard : WhirHonestNonceScope.Guarded pre) (le : ∀ w, (path pre w).length ≤ u.base.budget) :
    ∃ e : Set World, law e ≤ total u.base.budget + total u.base.budget ∧
      ∀ w ∉ e, OnPrefix u recipes space fields hl hr pre w := by
  let _ := u.base.nz
  obtain ⟨e,sz,good⟩ := both u pre
    (fun st => core u.base.pow18 u.base.d u.base.ctx u.base.budget
      (select u recipes space fields hl hr st))
    (fun st => WhirHonestQueryPhases.read u recipes space fields st.1) guard
  exact ⟨e,sz,fun w out => good w out (le w)⟩

def Selected := OnPrefix u recipes space fields hl hr (collectState u recipes space aux l fields)

private theorem length_le {X : Type} (pre : Program X) (w : World) {q : ℕ}
    (h : WhirHonestAdaptivePlan.cost pre w ≤ q) : (path pre w).length ≤ q := h

theorem selected (room : WhirHonestFixedSampling.commands l u + WhirHonestFourRoots.budget l ≤ u.base.budget) :
    ∃ e : Set World, law e ≤ total u.base.budget + total u.base.budget ∧
      ∀ w ∉ e, Selected u recipes space aux l fields hl hr w :=
  protect u recipes space fields hl hr (collectState u recipes space aux l fields)
    (WhirHonestNonceState.guarded u recipes space aux l fields)
    (fun w => length_le _ w ((WhirHonestOuterCost.collector l w u recipes space aux fields).trans room))

end
end FormalProof4FHE.HasteBoots.WhirHonestScalarSelection

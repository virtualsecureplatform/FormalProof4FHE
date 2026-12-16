module
public import FormalProof4FHE.HasteBoots.WhirHonestGateTable
public import FormalProof4FHE.HasteBoots.WhirHonestStoppedVerifier
public import FormalProof4FHE.HasteBoots.WhirHonestStoppedSelection

@[expose] public section
/-! Reject insufficient capacity before collection. Passing designs use the unchanged stopped verifier. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGateVerifier
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestGateTable (Checked inputs Table fixedWires dynamicWires)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirFixedAssignment (Fixed)
open WhirHonestAdaptivePlan (value cost)
open WhirHonestSelectedVerifier (incorrect)
open WhirHonestStoppedSelection (stopped)
open WhirHonestMeasuredRelease (Reported)
open WhirAcceptTransfer (event)
open WhirPbsHonest (Wiring)
noncomputable section

def guard {A : Type} (b : Bool) (f : b = true → Program (Option A)) :=
  if h : b = true then f h else .pure none

private theorem guarded {A : Type} (b : Bool) (f : b = true → Program (Option A))
    (bad : A → Prop) (ok : ∀ h, law (event (f h) bad) ≤ 1 / 2^81) :
    law (event (guard b f) bad) ≤ 1 / 2^81 := by
  unfold guard
  split
  · exact ok _
  · have empty : event (.pure none) bad = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨a,ha,_⟩
      exact (Option.some_ne_none a) (show (none : Option A) = some a from ha).symm
    rw [empty,measure_empty]
    exact bot_le

variable (s : Checked) {S R : Type} {Q H : ℕ} (aux : Auxiliary S R Q H) (l : Layout)
    (fields : Roots → Fields s.design.c.index s.design.c.k)

def outer := guard s.ready fun h =>
  let i := inputs s h
  WhirHonestStoppedVerifier.run (fixed i) (plans i) (space i) aux l fields

def issued (w : World) := ∃ h : s.ready = true,
  let i := inputs s h
  Reported (fixed i) (plans i) (space i) aux l fields w

def installed := guard s.ready fun h =>
  let i := inputs s h
  stopped (WhirHonestWindowCalls.pick (fixed i) (plans i) (space i) aux l fields)

def selector := guard s.ready fun h =>
  let i := inputs s h
  stopped (WhirHonestQuerySelector.program aux l (fixed i) (plans i) (space i) fields)

def falseClaim := s.design.claim.output ≠ WhirPbsRelation.result s.design.claim

theorem rejected (h : s.ready = false) :
    outer s aux l fields = .pure none ∧ installed s aux l fields = .pure none ∧
      selector s aux l fields = .pure none := by
  have no : ¬ s.ready = true := by simp [h]
  unfold outer installed selector guard
  rw [dite_eq_right no,dite_eq_right no,dite_eq_right no]
  exact ⟨rfl,rfl,rfl⟩

theorem accepted (w : World) :
    value (outer s aux l fields) w ≠ none ↔
      ∃ h : s.ready = true, let i := inputs s h
        WhirHonestMeasuredRelease.Pass (fixed i) (plans i) (space i) aux l fields w := by
  unfold outer guard
  split
  next h =>
    refine ⟨fun yes => ⟨h,?_⟩,?_⟩
    · exact (WhirHonestStoppedVerifier.accepted _ _ _ _ _ _ w).mp yes
    · rintro ⟨_,ok⟩
      exact (WhirHonestStoppedVerifier.accepted _ _ _ _ _ _ w).mpr ok
  next no =>
    exact ⟨fun yes => (yes rfl).elim,fun ⟨h,_⟩ => (no h).elim⟩

theorem calls (w : World) : cost (outer s aux l fields) w ≤ 2^46 := by
  unfold outer guard
  split
  · exact WhirHonestStoppedVerifier.calls _ _ _ _ _ _ w
  · exact Nat.zero_le _

theorem reports :
    law {w | value (outer s aux l fields) w ≠ none ∧ ¬ issued s aux l fields w} ≤ 1 / 2^80 := by
  unfold outer guard
  split
  next h =>
    let i := inputs s h
    refine (measure_mono ?_).trans
      (WhirHonestStoppedVerifier.reports (fixed i) (plans i) (space i) aux l fields)
    exact fun w bad => ⟨bad.1,fun ok => bad.2 ⟨h,ok⟩⟩
  next no =>
    refine (measure_mono (t := ∅) ?_).trans ?_
    · exact fun w bad => (bad.1 rfl).elim
    · rw [measure_empty]
      exact bot_le

theorem output : law (event (outer s aux l fields) (fun _ => falseClaim s)) ≤ 1 / 2^81 := by
  apply guarded
  intro h
  let i := inputs s h
  exact WhirHonestStoppedVerifier.output (fixed i) (plans i) (space i) aux l fields

theorem installedOutput : law (event (installed s aux l fields) incorrect) ≤ 1 / 2^81 := by
  apply guarded
  intro h
  let i := inputs s h
  exact WhirHonestStoppedSelection.installed (fixed i) (plans i) (space i) aux l fields

theorem selectorOutput : law (event (selector s aux l fields) incorrect) ≤ 1 / 2^81 := by
  apply guarded
  intro h
  let i := inputs s h
  exact WhirHonestStoppedSelection.selector (fixed i) (plans i) (space i) aux l fields

structure Guarantees : Prop where
  bounded : ∀ w, cost (outer s aux l fields) w ≤ 2^46
  correct : law (event (outer s aux l fields) (fun _ => falseClaim s)) ≤ 1 / 2^81
  tables : law {w | value (outer s aux l fields) w ≠ none ∧ ¬ issued s aux l fields w} ≤ 1 / 2^80
  package : law (event (installed s aux l fields) incorrect) ≤ 1 / 2^81
  selection : law (event (selector s aux l fields) incorrect) ≤ 1 / 2^81

theorem verified : Guarantees s aux l fields :=
  ⟨calls s aux l fields,output s aux l fields,reports s aux l fields,
    installedOutput s aux l fields,selectorOutput s aux l fields⟩

variable {ι : Type} [Fintype ι] (t : Table ι) (route : Digest → ι)
    (header : Roots → Fields t.c.index t.c.k)

theorem perEntry (w : ι → Wiring t.c.m t.claim.n) :
    Guarantees (fixedWires t route w) aux l header :=
  verified (fixedWires t route w) aux l header

theorem perDigest (w : Digest → Wiring t.c.m t.claim.n) :
    Guarantees (dynamicWires t route w) aux l header :=
  verified (dynamicWires t route w) aux l header

theorem original (i : WhirHonestGateInputs.Design) (ok : ∀ r, WhirHonestGateInputs.check i r = true)
    (f : Roots → Fields i.c.index i.c.k) :
    let j := WhirHonestGateInputs.build i ok
    outer (WhirHonestGateTable.reference i) aux l f =
      WhirHonestStoppedVerifier.run (fixed j) (plans j) (space j) aux l f := by
  unfold outer guard
  rw [dite_eq_left ((WhirHonestGateTable.referenceTest i).mpr ok)]
  rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestGateVerifier

module
public import FormalProof4FHE.HasteBoots.HayateRustContext
public import FormalProof4FHE.HasteBoots.HayateRustDeferred

@[expose] public section
/-!
# Deferred order checks at an arbitrary reader position

The declaration occupies a role-specific parent slot. Before it is
published every source-dependent check has an empty domain. Once the
reader can see it the checks use the submitted rows and the actual
lookup history at that position.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustOrderRead

open HayateReadRows (Plan)
open HayateDeferredLayout (Source readSource)
open HayateDeferredBytes (claims rowMaps)
open HayatePayload (fields parent child atSlot)
open HayateGeometryPlans (Consistent maps)
open HayateStageView (Ordered equal)
open HayateStageOrder (rotation switching)
open HayateRustDeferred (claimName)
open NativeRootMessage (Digest)
open HayateHistory (Page)
open HayateProfiles (Tape)
open HayateLocations (Version count keyCount)
open HayateLoggedReader (mainOrder keyOrder)
open scoped Classical
noncomputable section

variable {r k e : ℕ} {p : Plan r} {v : Version} {z : Page} {b : Bool}
    {ct : Digest} {l : List Tape} {u : Source p} {small : k ≤ 1024}
def ChecksAt (p : Plan r) (v : Version) (k e : ℕ) (ct : Digest) (b : Bool)
    (z : Page) (l : List Tape) :=
  Ordered p ct b z (if b then rotation v k (equal p) else switching v k (equal p)) ∧
  HayateTerminalRecovery.Guard p v k ct b z ∧
  HayateProjectionGuard.Guard p v k e ct b z l ∧
  (b = true → Consistent v k p z)

theorem no_source
    (early : (fields claimName (parent z)).length ≤ if b then 0 else 1) :
    readSource p ct b z = none := by
  have absent : atSlot (parent z) claimName (if b then 0 else 1) = none :=
    List.getElem?_eq_none early
  have hs : claims p ct (if b then 0 else 1) z = none := by
    cases eq : claims p ct (if b then 0 else 1) z with
    | none => rfl
    | some a =>
      have msg := (HayateDeferredBytes.parent_claims ..).mp eq
      unfold claimName at absent
      rw [absent] at msg
      contradiction
  rw [readSource,hs,Option.bind_none]

theorem no_maps (absent : atSlot (child z) "LiftWHIR deferred row layouts v1" 0 = none) :
    Consistent v k p z := by
  intro rows hit
  have msg := (HayateDeferredBytes.layouts ..).mp hit
  rw [absent] at msg
  contradiction

theorem consistent (read : readSource p ct true z = some u)
    (shape : u.layout = some (maps v k p)) : Consistent v k p z := by
  intro rows hit
  simp only [readSource,ite_true,HayateMessageRead.both,Option.bind_eq_some_iff,
    Option.map_eq_some_iff] at read
  obtain ⟨_,_,_,_,a,ha,_,_,rfl⟩ := read
  exact (Option.some.inj (hit.symm.trans ha)).trans (Option.some.inj shape)

theorem early (before : (fields claimName (parent z)).length ≤ if b then 0 else 1)
    (absent : b = true → atSlot (child z) "LiftWHIR deferred row layouts v1" 0 = none) :
    ChecksAt p v k e ct b z l := by
  have bad := @no_source _ p z b ct before
  refine ⟨?_,?_,?_,fun eq => no_maps (absent eq)⟩
  all_goals intro _ hit; rw [bad] at hit; contradiction
theorem transport {r' : ℕ} {p' : Plan r'} (size : r = r') (same : HEq p' p)
    (ok : ChecksAt p v k e ct b z l) : ChecksAt p' v k e ct b z l := by
  subst r'
  cases eq_of_heq same
  exact ok

theorem main {a : HayateRecordedNames.Main v k}
    (ok : ChecksAt (HayateGeometryPlans.rotation v k small a.header)
      v k e a.matrix true z l) :
    mainOrder e l small a z ∧ Consistent v k ((a.plan e z).plan small).rows z :=
  ⟨⟨ok.1,ok.2.1,ok.2.2.1⟩,ok.2.2.2 rfl⟩

theorem key {a : HayateRecordedNames.Key k}
    (ok : ChecksAt (HayateGeometryPlans.switching k small a.header)
      v k e a.matrix false z l) : keyOrder e l small v a z :=
  ⟨ok.1,ok.2.1,ok.2.2.1⟩
theorem ChecksAt.reading (ok : ChecksAt p v k e ct b z l) :
    ChecksAt (HayateRustOuter.reading p b z) v k e ct b z l := by
  unfold HayateRustOuter.reading
  split
  · refine ⟨?_,?_,?_,fun h => ok.2.2.2 h⟩
    all_goals
      intro data read
      rw [HayateRustOuter.source] at read
      obtain ⟨src,hit,rfl⟩ := Option.map_eq_some_iff.mp read
    · exact ok.1 src hit
    · exact ok.2.1 src hit
    exact ok.2.2.1 src hit
  exact ok
end
end FormalProof4FHE.HasteBoots.HayateRustOrderRead

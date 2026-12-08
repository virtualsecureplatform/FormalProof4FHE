module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalAccounting
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open OracleProgram (Program run)
open MeasureTheory
noncomputable section

variable {M : Type} (bundle : Bundle) (setup : Program (Deployment M)) (a : Machine)

def firstBadAt (e : Tape × World) (n : ℕ) : Prop :=
  badAt bundle setup a e n ∧ ∀ k < n, ¬badAt bundle setup a e k

theorem exists_firstBadAt (e : Tape × World) :
    (∃ n, badAt bundle setup a e n) ↔ ∃ n, firstBadAt bundle setup a e n := by
  classical
  constructor
  · intro h
    exact ⟨Nat.find h,Nat.find_spec h,fun _ hk => Nat.find_min h hk⟩
  · rintro ⟨n,h⟩
    exact ⟨n,h.1⟩

theorem firstBadAt_measurable (n : ℕ) : MeasurableSet {e | firstBadAt bundle setup a e n} := by
  have eqn : {e | firstBadAt bundle setup a e n} =
      {e | badAt bundle setup a e n} ∩ (⋃ i : Fin n, {e | badAt bundle setup a e i})ᶜ := by
    ext e
    simp [firstBadAt]
    exact fun _ => ⟨fun h i => h i i.isLt, fun h k hk => h ⟨k,hk⟩⟩
  rw [eqn]
  exact (bad_measurable bundle setup a n).inter (MeasurableSet.iUnion (fun i : Fin n => bad_measurable bundle setup a i)).compl

theorem firstBadAt_disjoint : Pairwise (fun n k : ℕ =>
    Disjoint {e | firstBadAt bundle setup a e n} {e | firstBadAt bundle setup a e k}) := by
  intro n k ne
  apply Set.disjoint_left.mpr
  intro e hn hk
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact hk.2 n lt hn.1
  · exact hn.2 k gt hk.1

/-- Reusing the bytes of a previous service submission gives the same badness
decision, even after intervening calls change the attacker's registers. -/
theorem badAt_resend (e : Tape × World) (i j : ℕ)
    (si : e ∈ sent bundle setup a i) (sj : e ∈ sent bundle setup a j)
    (same : (state bundle (run setup e.2).run.1 a e i).machine.tapes 0 =
      (state bundle (run setup e.2).run.1 a e j).machine.tapes 0) :
    badAt bundle setup a e i ↔ badAt bundle setup a e j := by
  unfold badAt
  simp only [show calls a (state bundle (run setup e.2).run.1 a e i) = true from si,
    show calls a (state bundle (run setup e.2).run.1 a e j) = true from sj,same]

theorem firstBadAt_new_request (e : Tape × World) {i j : ℕ} (earlier : i < j)
    (sentEarlier : e ∈ sent bundle setup a i) (first : firstBadAt bundle setup a e j) :
    (state bundle (run setup e.2).run.1 a e i).machine.tapes 0 ≠
      (state bundle (run setup e.2).run.1 a e j).machine.tapes 0 := by
  intro same
  exact first.2 i earlier ((badAt_resend bundle setup a e i j sentEarlier first.1.1 same).mpr first.1)

variable (comparison : ConstructedGoldPbsMachineHistory.Adversary M)

def firstUncovered (e : Tape × World) : Prop :=
  ∃ n, firstBadAt bundle setup a e n ∧ uncoveredAt bundle setup a comparison e n

theorem first_external_risk (auth : Authenticated setup) :
    let μ := comparison.coins.prod law
    (2 : ENNReal)^128 * μ {e | ∃ n, badAt bundle setup a e n} ≤
      (171/1024 + 300/1024 : ENNReal) *
        PrivateCoinByteWork.expectedWork comparison.coins comparison.code comparison.publicData comparison.privateData +
      (2 : ENNReal)^128 * μ {e | firstUncovered bundle setup a comparison e} := by
  intro μ
  have cover : {e | ∃ n, badAt bundle setup a e n} ⊆
      {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle comparison.code comparison.publicData comparison.privateData e} ∪
      {e | firstUncovered bundle setup a comparison e} := by
    intro e h
    obtain ⟨n,first⟩ := (exists_firstBadAt bundle setup a e).mp h
    exact (split bundle setup a comparison auth e n first.1).imp_right (fun u => ⟨n,first,u⟩)
  apply (mul_le_mul_of_nonneg_left ((measure_mono cover).trans (measure_union_le _ _)) (by positivity)).trans
  rw [mul_add]
  exact add_le_add (ConstructedGoldPbsCalibratedSoundness.forged_work_fraction _ _ _ _ _ _) le_rfl

theorem work_128_of_first_uncovered (auth : Authenticated setup)
    (cost : PrivateCoinByteWork.expectedWork comparison.coins comparison.code comparison.publicData comparison.privateData ≤
      expectedServiceWork bundle setup a (comparison.coins.prod law))
    (residual : (2 : ENNReal)^128 * (comparison.coins.prod law) {e | firstUncovered bundle setup a comparison e} ≤
      (553/1024 : ENNReal) * expectedServiceWork bundle setup a (comparison.coins.prod law)) :
    (2 : ENNReal)^128 * (comparison.coins.prod law) {e | ∃ n, badAt bundle setup a e n} ≤
      expectedServiceWork bundle setup a (comparison.coins.prod law) := by
  apply (first_external_risk bundle setup a comparison auth).trans
  apply (add_le_add (mul_le_mul' le_rfl cost) residual).trans
  rw [←add_mul]
  apply mul_le_of_le_one_left' _
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier

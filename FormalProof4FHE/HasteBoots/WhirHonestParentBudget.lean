module
public import FormalProof4FHE.HasteBoots.WhirHonestParentCover

@[expose] public section
/-! Charge only the reference sumchecks for an accepted parent and proof wire. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestParentBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirCausalQueries (sumPrice nonneg)
open WhirHonestParentCover (price Reference selected covered)
open WhirHonestParentAgreement (Agree)
open WhirHonestJointPlan (Setup program)
open WhirHonestJointOod (fixed)
open WhirHonestAdaptiveRounds (Plan reached)
open WhirHonestJointChain (linked)
open WhirRepresentative (Geometry step Accepted final)
open WhirSharedMachine (history)
open WhirRoundChain (Chain)
open WhirHonestQueryState (State collectState)
open WhirFixedAssignment (Fixed)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
noncomputable section

variable {n m k g : ℕ}

theorem numeric (q r : ℕ) (hq : q ≤ 2^46) (size : r ≤ 2^76)
    (grind : g = 17 ∨ g = 18) : price q g r ≤ 1 / 2^(67+g) := by
  have bound : (1/2^130 : ℚ) + 2^46 * sumPrice g + 2^76 * (1/2^163) ≤ 1 / 2^(67+g) := by
    rcases grind with rfl | rfl <;> decide +kernel
  have pos : 0 ≤ (sumPrice g : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
      (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity)] at h
  simp only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^130),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^(67+g)),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^163),ENNReal.ofReal_one,
    ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  exact (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hq : (q : ENNReal) ≤ 2^46) bot_le)) (mul_le_mul_of_nonneg_right
    (by exact_mod_cast size : (r : ENNReal) ≤ 2^76) bot_le)).trans h

variable [NeZero k] {X : Type} (pre : OracleProgram.Program X) (choose : X → Setup n m k g)
    (pr ctx : Digest) (q : ℕ) (z : Geometry g) (refs : Finset (Reference n m k))

private theorem at_parent (v : Plan n m k g) (u : World)
    (h : covered refs v u → linked v u) :
    ∀ a p o, Accepted v.z v.pr v.pub v.q v.fuel v.init u a p o →
      (∃ r ∈ refs, r.2 = v.fuel ∧ Agree v.pub r.1 a p) →
      ∃ tr, reached v u a p o tr ∧
        Chain v.pr v.pub v.z v.q u (final v.z v.pr v.pub v.q v.fuel v.init u) a p o tr := by
  intro a p o hit matchRef
  refine h ?_ a p o hit
  intro b s t tr reach
  have eq : some (a,p,o) = some (b,s,t) := Sum.inr.inj (hit.symm.trans reach.1)
  obtain ⟨rfl,rfl,rfl⟩ := (show a = b ∧ p = s ∧ o = t from by
    simpa only [Option.some.injEq,Prod.mk.injEq] using eq)
  exact matchRef

def verified (u : World) :=
  let v := selected pre choose pr ctx q z u
  ∀ a p o, (history (step k) q (program pre (fixed choose z) pr ctx q) u).1 = .inr (some (a,p,o)) →
    (∃ r ∈ refs, r.2 = v.fuel ∧ Agree v.pub r.1 a p) →
    ∃ tr, reached v u a p o tr ∧ Chain pr v.pub z q u
      (WhirMerkleCache.cache (step k) (program pre (fixed choose z) pr ctx q) q u) a p o tr

theorem machine (sep : WhirHonestNonceScope.Separated pre) (hq : q ≤ 2^46)
    (size : refs.card ≤ 2^76) :
    ∃ e : Set World, law e ≤ 1 / 2^(67+g) ∧
      ∀ u ∉ e, verified pre choose pr ctx q z refs u := by
  obtain ⟨e,se,ok⟩ := WhirHonestParentCover.machine pre choose pr ctx q z refs sep hq
  refine ⟨e,se.trans (numeric q _ hq size z.grind),?_⟩
  intro u out a p o hit ref
  let v := selected pre choose pr ctx q z u
  have acc := (WhirHonestJointPlan.accepted pre (fixed choose z) pr ctx q u a p o).mpr hit
  rw [← WhirHonestJointPlan.cache pre (fixed choose z) pr ctx q u]
  exact at_parent refs v u (ok u out) a p o acc ref

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {Q h : ℕ} (aux : Auxiliary S R Q h) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

theorem state (select : State → Setup n m k g) (hq : q ≤ 2^46) (size : refs.card ≤ 2^76) :
    ∃ e : Set World, law e ≤ 1 / 2^(67+g) ∧ ∀ w ∉ e,
      verified (collectState u recipes space aux l fields) select pr ctx q z refs w :=
  machine _ select pr ctx q z refs (WhirHonestNonceState.domains u recipes space aux l fields)
    hq size

end
end FormalProof4FHE.HasteBoots.WhirHonestParentBudget

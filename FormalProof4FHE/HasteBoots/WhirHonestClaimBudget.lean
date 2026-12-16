module
public import FormalProof4FHE.HasteBoots.WhirHonestAdaptiveClaims

@[expose] public section
/-! Bound adaptive choice among guarded computations, even with unrestricted access during choice. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestClaimBudget
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost)
open WhirHonestOuterRun (core)
open WhirHonestWideOpening (price)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptiveClaims (completed sound simultaneous)
open WhirHonestWidePrice (limit)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {Y ι : Type} [Fintype ι]
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ)
    (proxy : ι → Program Y) (pick : ι → Y → Selection br ks index n m k)

def failure (w : World) :=
  ∃ i, let s := pick i (answer (proxy i) w)
       cost (proxy i) w + cost (core pow18 pr ctx b s) w ≤ q ∧
       ∃ a, completed pow18 pr ctx b s w a ∧ ¬ sound s a

theorem family (guard : ∀ i, Guarded (proxy i)) (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx q b proxy pick w} ≤
      (Fintype.card ι : ENNReal) * price pow18 q b n := by
  choose E small safe using
    fun i => simultaneous pow18 pr ctx q b (proxy i) (pick i) (guard i) hq
  calc
    _ ≤ law (⋃ i, E i) := by
      apply measure_mono
      rintro w ⟨i,short,a,hit,wrong⟩
      exact Set.mem_iUnion.mpr ⟨i,by
        by_contra out
        exact wrong (safe i w out short a hit)⟩
    _ ≤ ∑' i, law (E i) := measure_iUnion_le _
    _ ≤ ∑' _i : ι, price pow18 q b n := ENNReal.tsum_le_tsum small
    _ = _ := by simp [tsum_fintype]

/-- Only the selection and the cost comparison must agree for one family member. -/
theorem coveredChoice {X : Type} (pre : Program X)
    (choose : X → Selection br ks index n m k)
    (guard : ∀ i, Guarded (proxy i)) (hq : q ≤ 2^128) :
    law {w | WhirHonestAdaptiveClaims.bad pow18 pr ctx q b pre choose w ∧
      ∃ i, pick i (answer (proxy i) w) = choose (answer pre w) ∧ cost (proxy i) w ≤ cost pre w} ≤
      (Fintype.card ι : ENNReal) * price pow18 q b n := by
  refine (measure_mono ?_).trans (family pow18 pr ctx q b proxy pick guard hq)
  rintro w ⟨⟨short,a,hit,wrong⟩,i,eq,le⟩
  refine ⟨i,?_⟩
  dsimp only
  rw [eq]
  exact ⟨(Nat.add_le_add_right le _).trans short,a,hit,wrong⟩

theorem cleanLimit {X : Type} (pre : Program X)
    (choose : X → Selection br ks index n m k) (hn : b * n ≤ 2^140) :
    law {w | WhirHonestAdaptiveClaims.bad pow18 pr ctx limit b pre choose w ∧
      WhirHonestLocalScope.clean pre w} ≤ 1 / 2^81 := by
  exact (WhirHonestAdaptiveClaims.cleanRun pow18 pr ctx limit b pre choose
    WhirHonestWidePrice.range.2).trans ((le_add_right le_rfl).trans
      (WhirHonestWidePrice.output pow18 b n hn))

variable (menu : ι → Selection br ks index n m k)

def menuFailure (w : World) :=
  ∃ i a, completed pow18 pr ctx b (menu i) w a ∧ ¬ sound (menu i) a

theorem finiteMenu (hb : b ≤ 2^128) :
    law {w | menuFailure pow18 pr ctx b menu w} ≤
      (Fintype.card ι : ENNReal) * price pow18 b b n := by
  refine (measure_mono ?_).trans (family pow18 pr ctx b b (fun _ : ι => .pure ())
    (fun i _ => menu i) (fun _ => WhirHonestNonceScope.blank _) hb)
  rintro w ⟨i,a,hit,wrong⟩
  refine ⟨i,?_,a,hit,wrong⟩
  obtain ⟨p,o,done⟩ := hit
  change 0 + cost (core pow18 pr ctx b (menu i)) w ≤ b
  rw [zero_add]
  exact ((WhirPrefixCongruence.done b _).mp done).1

theorem binary (choices : Bool → Selection br ks index n m k) (hn : limit * n ≤ 2^140) :
    law {w | menuFailure pow18 pr ctx limit choices w} ≤ 1 / 2^80 := by
  refine (finiteMenu pow18 pr ctx limit choices WhirHonestWidePrice.range.2).trans ?_
  refine (mul_le_mul' le_rfl ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 limit n hn))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

end
end FormalProof4FHE.HasteBoots.WhirHonestClaimBudget

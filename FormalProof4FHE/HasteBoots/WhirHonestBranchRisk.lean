module
public import FormalProof4FHE.HasteBoots.WhirHonestBranchReplay
public import FormalProof4FHE.HasteBoots.WhirHonestClaimBudget

@[expose] public section
/-! Charge distinct restricted continuations after projecting the preparation to its selection. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBranchRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value charge result)
open WhirHonestAdaptiveClaims (bad completed sound)
open WhirHonestOuterRun (core)
open WhirHonestBranchReplay (proxy branches reads exactReplay guarded)
open WhirHonestWideOpening (price)
open WhirHonestWidePrice (limit)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

def project := OracleProgram.bind pre (fun x => Program.pure (choose x))

def count (w : World) := branches w (project pre choose)

def failure (w : World) :=
  let s := choose (answer pre w)
  reads w (project pre choose) + cost (core pow18 pr ctx b s) w ≤ q ∧
    ∃ a, completed pow18 pr ctx b s w a ∧ ¬ sound s a

theorem includes (w : World) (hit : bad pow18 pr ctx q b pre choose w) :
    failure pow18 pr ctx q b pre choose w := by
  have le := WhirHonestBranchReplay.reads_le (project pre choose) w
  unfold project at le
  rw [charge] at le
  exact ⟨(Nat.add_le_add_right le _).trans hit.1,hit.2⟩

theorem bounded (M : ℕ) (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx q b pre choose w ∧ count pre choose w ≤ M} ≤
      (M : ENNReal) * price pow18 q b n := by
  let p := project pre choose
  have bound := WhirHonestClaimBudget.family pow18 pr ctx q b
    (fun i : Fin M => proxy p i.val) (fun _ => id) (fun i => guarded p i.val) hq
  rw [Fintype.card_fin] at bound
  refine (measure_mono ?_).trans bound
  rintro w ⟨⟨short,hit⟩,small⟩
  obtain ⟨i,lt,eq,size⟩ := exactReplay p w
  have same : answer p w = choose (answer pre w) := by
    change value (project pre choose) w = _
    rw [project,result]
    rfl
  refine ⟨⟨i,lt.trans_le small⟩,?_⟩
  dsimp only [id]
  rw [eq,same,size]
  exact ⟨short,hit⟩

theorem residual (M : ℕ) (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx q b pre choose w} ≤
      (M : ENNReal) * price pow18 q b n + law {w | M < count pre choose w} := by
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans
    (add_le_add (bounded pow18 pr ctx q b pre choose M hq) le_rfl))
  intro w h
  exact (le_or_gt (count pre choose w) M).imp (fun small => ⟨h,small⟩) id

theorem bits (d : ℕ) (hd : d ≤ 81) (hn : b * n ≤ 2^140) :
    law {w | failure pow18 pr ctx limit b pre choose w ∧ count pre choose w ≤ 2^d} ≤
      1 / 2^(81-d) := by
  refine (bounded pow18 pr ctx limit b pre choose _ WhirHonestWidePrice.range.2).trans ?_
  refine (mul_le_mul' le_rfl ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 b n hn))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,Nat.add_sub_of_le hd,one_mul]

end
end FormalProof4FHE.HasteBoots.WhirHonestBranchRisk

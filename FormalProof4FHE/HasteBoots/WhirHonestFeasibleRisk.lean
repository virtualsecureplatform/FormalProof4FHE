module
public import FormalProof4FHE.HasteBoots.WhirHonestFeasible

@[expose] public section
/-! Charge only feasible selection branches on a specified set of shared worlds. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFeasibleRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirLookupRegistration (Setup)
open WhirGroundQueries (answer)
open WhirHonestAdaptiveVerifier (Selection)
open WhirHonestAdaptivePlan (cost value result)
open WhirHonestAdaptiveClaims (completed sound)
open WhirHonestBranchRisk (project failure)
open WhirHonestFeasible (trim replay)
open WhirHonestBranchTree (tree)
open WhirHonestOuterRun (core)
open WhirHonestBranchReplay (proxy branches reads exactReplay guarded)
open WhirHonestWideOpening (price)
open WhirHonestWidePrice (limit)
noncomputable section

variable {br ks : Setup} {index n m k : ℕ} [NeZero k] {X : Type}
    (pow18 : Bool) (pr ctx : Digest) (q b : ℕ) (pre : Program X)
    (choose : X → Selection br ks index n m k)

    (s : Set World)

def plan := trim (project pre choose) s

def count (w : World) := branches w (plan pre choose s)

def loss (w : World) :=
  let u := choose (answer pre w)
  w ∈ s ∧ reads w (plan pre choose s) + cost (core pow18 pr ctx b u) w ≤ q ∧
    ∃ a, completed pow18 pr ctx b u w a ∧ ¬ sound u a

omit [NeZero k] in
theorem same (w : World) (hw : w ∈ s) :
    answer (plan pre choose s) w = choose (answer pre w) := by
  refine (replay s (project pre choose) w hw).1.trans ?_
  change value (project pre choose) w = _
  rw [project,result]
  rfl

omit [NeZero k] in
theorem fewer (w : World) (hw : w ∈ s) :
    count pre choose s w ≤ WhirHonestBranchRisk.count pre choose w :=
  (replay s (project pre choose) w hw).2.2

theorem includes (w : World) (hw : w ∈ s) (hit : failure pow18 pr ctx q b pre choose w) :
    loss pow18 pr ctx q b pre choose s w :=
  ⟨hw,(Nat.add_le_add_right (replay s (project pre choose) w hw).2.1 _).trans hit.1,hit.2⟩

private theorem transfer (M : ℕ) (hq : q ≤ 2^128) (event : Set World)
    (code : ℕ → Program (Selection br ks index n m k))
    (safe : ∀ i, WhirHonestNonceScope.Guarded (code i))
    (cover : ∀ w ∈ event, loss pow18 pr ctx q b pre choose s w ∧
      ∃ i < M, answer (code i) w = answer (plan pre choose s) w ∧
        cost (code i) w = reads w (plan pre choose s)) :
    law event ≤ (M : ENNReal) * price pow18 q b n := by
  have bound := WhirHonestClaimBudget.family pow18 pr ctx q b
    (fun i : Fin M => code i.val) (fun _ => id) (fun i => safe i.val) hq
  rw [Fintype.card_fin] at bound
  refine (measure_mono ?_).trans bound
  intro w hw
  obtain ⟨⟨inside,short,hit⟩,i,lt,eq,len⟩ := cover w hw
  refine ⟨⟨i,lt⟩,?_⟩
  dsimp only [id]
  rw [eq,same pre choose s w inside,len]
  exact ⟨short,hit⟩

theorem treeBound (hq : q ≤ 2^128) :
    law {w | loss pow18 pr ctx q b pre choose s w} ≤
      ((tree (plan pre choose s)).size : ENNReal) * price pow18 q b n := by
  let t := tree (plan pre choose s)
  exact transfer pow18 pr ctx q b pre choose s t.size hq _ t.code t.safe
    (fun w hit => ⟨hit,t.replay w⟩)

theorem bounded (M : ℕ) (hq : q ≤ 2^128) :
    law {w | loss pow18 pr ctx q b pre choose s w ∧ count pre choose s w ≤ M} ≤
      (M : ENNReal) * price pow18 q b n := by
  let p := plan pre choose s
  apply transfer pow18 pr ctx q b pre choose s M hq _ (proxy p) (guarded p)
  rintro w ⟨hit,small⟩
  obtain ⟨i,lt,eq,len⟩ := exactReplay p w
  exact ⟨hit,i,lt.trans_le small,eq,len⟩

theorem bits (d : ℕ) (hd : d ≤ 81) (hn : b * n ≤ 2^140) :
    law {w | loss pow18 pr ctx limit b pre choose s w ∧ count pre choose s w ≤ 2^d} ≤
      1 / 2^(81-d) := by
  refine (bounded pow18 pr ctx limit b pre choose s _ WhirHonestWidePrice.range.2).trans ?_
  refine (mul_le_mul' le_rfl ((le_add_right le_rfl).trans
    (WhirHonestWidePrice.output pow18 b n hn))).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_one, ENNReal.toReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),
    ← pow_add,Nat.add_sub_of_le hd,one_mul]

/-- Only worlds reaching completion within the original budgets need to be covered. -/
def accepting (w : World) :=
  let u := choose (answer pre w)
  reads w (project pre choose) + cost (core pow18 pr ctx b u) w ≤ q ∧
    ∃ a, completed pow18 pr ctx b u w a

theorem accepted (hq : q ≤ 2^128) :
    law {w | failure pow18 pr ctx q b pre choose w} ≤
      ((tree (plan pre choose {w | accepting pow18 pr ctx q b pre choose w})).size : ENNReal) *
        price pow18 q b n := by
  refine (measure_mono ?_).trans (treeBound pow18 pr ctx q b pre choose _ hq)
  rintro w h
  refine includes pow18 pr ctx q b pre choose _ w ?_ h
  obtain ⟨fit,a,hit,_⟩ := h
  exact ⟨fit,a,hit⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFeasibleRisk

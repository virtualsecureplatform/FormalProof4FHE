module
public import FormalProof4FHE.HasteBoots.HayateSwitchChoice
public import FormalProof4FHE.HasteBoots.HayateSwitchQrom

@[expose] public section
/-! Combining a setup bound with the real success probability of a quantum
algorithm. The prover can use a different computation and initial state
for each public setup. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace PublicCoin

open Plan
set_option maxRecDepth 11000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

open NativeFields HayateDesign

variable {g : Fin 6 → Goldilocks} {a : Setup} {i : Fin 6}
open HayateFiatShamir MeasureTheory Quantum
open scoped ENNReal

theorem setup_risk {T : Type} [Fintype T] [Nonempty T] {P : T → Prop}
    (small : setupBound P) (risk : T → ℝ≥0∞) (total : ∀ t, risk t ≤ 1)
    {ε : ℝ≥0∞} (good : ∀ t, P t → risk t ≤ ε) :
    avg risk ≤ ENNReal.ofReal (6 / (2:ℝ)^268) + ε := by
  let B := exceptions P
  let miss := fun t => if t ∈ B then (1 : ℝ≥0∞) else 0
  have le (t) : risk t ≤ miss t + ε := by
    by_cases h : t ∈ B
    · simpa [miss,h] using (total t).trans (le_add_of_nonneg_right (bot_le : 0 ≤ ε))
    · have ht : P t := Classical.byContradiction fun bad => h (mem_filter.mpr ⟨mem_univ _,bad⟩)
      simpa [miss,h] using good t ht
  have add : avg (fun t => miss t + ε) = avg miss + ε := by
    conv_rhs => rhs; rw [← avg_const (A := T) ε]
    simp only [avg,mul_add,sum_add_distrib]
  refine (avg_mono le).trans (add.le.trans (add_le_add_left ?_ _))
  have rate : (B.card : ℝ) / Fintype.card T ≤ 6 / (2:ℝ)^268 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast small
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal rate)
  unfold avg miss
  simp only [mul_ite,mul_one,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity),
    sum_const,nsmul_eq_mul,mul_one_div]


/-- VCVio's two independent limits count total parallel query uses and
the number of queried points. Both limits are imposed on the computation. -/
structure Attack (Z : Type) [Fintype Z] [DecidableEq Z] where
  L : LocalSig
  W : QReg → Type
  A : QReg
  I : L.Interp
  adv : QuantumComp L (qromBatchSpec Z Response) W A
  ρ : SubState A
  q : ℕ
  Q : ℕ
  total : adv.IsTotalQueryBound q
  points : adv.IsPointBound Q
  qt : q ≤ 2^64
  pt : Q ≤ 2^64

namespace Attack

variable {Z : Type} [Fintype Z] [DecidableEq Z] (b : Attack Z)

abbrev Leaf := Σ B, b.W B

def probability (win : (Z → Response) → b.Leaf → Prop) :=
  success b.I b.adv b.ρ win

theorem atMostOne (win : (Z → Response) → b.Leaf → Prop) :
    b.probability win ≤ 1 :=
  avg_le fun _ => measure_le_one _ _

end Attack

end PublicCoin

end
end FormalProof4FHE.HasteBoots.HayateSwitch

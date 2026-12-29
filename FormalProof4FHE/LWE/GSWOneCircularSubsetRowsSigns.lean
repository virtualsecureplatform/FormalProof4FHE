import FormalProof4FHE.LWE.GSWOneCircularSubsetRowsMove

/-! # Mean square estimates for the alternating sum of overlap experiments -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SubsetRows
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open TriangleCenter (yes)
open SampleMix (fixed)
open CoupledVote (paired actual reference)
open HiddenRow (trial)

/-! ## Separating a matching count from all other counts -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k
local notation "J" => FreeSet.index k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k)/3

def depth := Nat.log 2 B

theorem space : d ≤ B := by
  have hh : 2 * FreeSet.rounds k ≤ width J := by
    by_cases hl : 2 ≤ PrecisionBudget.span k
    · exact (Nat.mul_le_mul_right _ hl).trans (FreeSet.below k)
    have hr : FreeSet.rounds k = 0 := by
      unfold FreeSet.rounds
      rcases (show PrecisionBudget.span k = 0 ∨ PrecisionBudget.span k = 1 by omega) with ht|ht <;>
        rw [ht] <;> decide
    simp [hr]
  refine (Nat.mul_le_mul_right _ hh).trans_eq ?_
  unfold width narrowPrecision
  ring

theorem below : d < 2^(depth k+1) :=
  (space k).trans_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _)

theorem small (u : Ys) (j : Fin n) :
    (LatticeCrypto.centeredRepr ((low (depth k) ∘ u) j)).natAbs ≤ B := by
  have hb : 0 < B := by change 0 < (J+1)^4; positivity
  exact (size _ _).trans (Nat.pow_log_le_self 2 hb.ne')

noncomputable def testAt (F : offer) (X : Tr) (x : Ks) (p : ℕ) :=
  yes (move (depth k) p x (paired k F) X)

noncomputable def center (F : offer) (s x : Ks) (p : ℕ) :=
  if p = overlap s x then yes (actual k F) else yes (reference k F)

theorem concentration (hv : B ≤ v) (F : offer) (s x : Ks) (p : ℕ) (hp : p ≤ d) :
    (expectation (trial k s 0) fun X ↦ |testAt k F X x p - center k F s x p|) ≤ cost := by
  have hz : trial k s 0 = fixed s (Triangle.signal b s) := by rw [trial,zero_add]
  rw [hz]
  refine (Span.mono_E _ (bound (depth k) p x (paired k F) (center k F s x p))).trans ?_
  by_cases he : p = overlap s x
  · subst p
    rw [match_law,center,ite_eq_left rfl]
    refine Finset.expect_le Finset.univ_nonempty fun u _ ↦ ?_
    rw [add_comm]
    exact HiddenRow.paired_fixed k hv F s _ (small k u)
  · rw [miss_law _ _ _ _ (below k) hp he,center,ite_eq_right he]
    exact CoupledVote.ideal k F

end

/-! ## An alternating sum over all possible counts -/

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "adv" => GSWOneCircular.advantage (native k) (dimension k) (publicSamples k)
  (IntervalCover.noise k)
local notation "Tr" => IntervalTriangle.Table k
local notation "cost" => IntervalTriangle.cost k
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "counts" => Fin (aux k + 1)

theorem walsh {m : ℕ} (s x : Bits m) :
    (-1 : ℝ)^overlap s x = Parity.walsh s x := by
  rw [overlap,← Finset.prod_pow_eq_pow_sum,Parity.walsh,Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  cases (s i && x i) <;> norm_num [Parity.bitSign]

noncomputable def delta (F : offer) := yes (actual k F) - yes (reference k F)

theorem advantage (F : offer) : adv F = 2*|delta k F| := by
  rw [← CoupledVote.identity k F,two_mul]
  rfl

noncomputable def response (F : offer) (X : Tr) (x : Ks) :=
  ∑ p : counts, (-1 : ℝ)^p.val * (testAt k F X x p.val - yes (reference k F))

theorem centered (F : offer) (s x : Ks) :
    (∑ p : counts, (-1 : ℝ)^p.val * (center k F s x p.val - yes (reference k F))) =
      (Parity.walsh s x : ℝ) * delta k F := by
  let i : counts := ⟨overlap s x,Nat.lt_succ_of_le (overlap_le s x)⟩
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [i,center,↓reduceIte,walsh,delta]
  intro p _ hp
  have hn : p.val ≠ overlap s x := fun he ↦ hp (Fin.ext he)
  simp [center,hn]

theorem unit (F : offer) (s x : Ks) (X : Tr) (p : ℕ) :
    |testAt k F X x p - center k F s x p| ≤ 1 := by
  have hx : testAt k F X x p ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have hc : center k F s x p ∈ Set.Icc (0:ℝ) 1 := by
    unfold center
    split <;> exact VoteCurve.unit _
  exact abs_sub_le_iff.mpr ⟨sub_le_self _ hc.1 |>.trans hx.2,sub_le_self _ hx.1 |>.trans hc.2⟩

theorem signed_bound (F : offer) (s x : Ks) (X : Tr) :
    (response k F X x - (Parity.walsh s x : ℝ)*delta k F)^2 ≤
      (↑(d+1) : ℝ) * ∑ p : counts, |testAt k F X x p.val - center k F s x p.val| := by
  rw [← centered,response,← Finset.sum_sub_distrib]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) (Nat.cast_nonneg _)
  have hs := unit k F s x X p.val
  rw [← mul_sub,sub_sub_sub_cancel_right,← sq_abs,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul,sq]
  exact mul_le_of_le_one_right (abs_nonneg _) hs

end

section

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (aux k)
local notation "d" => aux k
local notation "counts" => Fin (aux k + 1)
local notation "cost" => IntervalTriangle.cost k

noncomputable def loss := (↑(d+1) : ℝ)^2 * cost

theorem square (hv : B ≤ v) (F : offer) (s x : Ks) :
    (expectation (trial k s 0) fun X ↦
      (response k F X x - (Parity.walsh s x : ℝ)*delta k F)^2) ≤ loss k := by
  refine (Span.mono_E _ (signed_bound k F s x)).trans ?_
  rw [expectation_const_mul,
    Span.sum_E _ (fun (p : counts) X ↦ |testAt k F X x p.val - center k F s x p.val|),
    loss,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have ht := Finset.sum_le_sum (s := Finset.univ) fun p : counts ↦ fun _ ↦
    concentration k hv F s x p.val (Nat.le_of_lt_succ p.isLt)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using ht

end

theorem small_loss : negligible (fun i ↦ ENNReal.ofReal (loss i)) := by
  have h := TriangleWeak.multiply (u := fun i ↦ (aux i + 1)^2)
    ((Tangent.Clique.Direct.Flip.Original.size + 1)^2)
    (fun i ↦ by
      rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
        Tangent.Clique.Direct.Flip.Original.size_eq]
      exact Nat.pow_le_pow_left (Nat.succ_le_succ (IntervalTriangle.room i)) 2)
    IntervalTriangle.small_cost
  simpa only [Nat.cast_pow,loss] using h

end FormalProof4FHE.LWE.GSWOneCircular.SubsetRows

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedDigitRare

/-! # Information-theoretic list bound when only low body digits affect parity -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open PublicRelation.ErrorBits (parity parity_val)
open Correction.Affine (Secret Body)
open Correction.Affine.Digits (active shift payoff rate endpoint)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)

open Correction.Affine.Rigidity.Public (swap)
local notation "stepSize" => (2 : ZMod (modulus k)) ^ cutoff k

variable {r : ℕ} (F : Fin r → Batch k → Secret k)

def LowOnly (f : Batch k → Secret k) :=
  ∀ (X : Batch k) (y : Body k), f (X.1,X.2 + stepSize • y) = f X

noncomputable def hitList (s : Secret k) (X : Batch k) : ℝ :=
  if ∃ i, F i X = s then 1 else 0

theorem uniform_hit (X : Batch k) :
    expectation ($ᵗ Secret k) (fun s ↦ hitList k F s X) ≤ (r:ℝ) * (1/2)^N := by
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  have h : (∑ s, hitList k F s X) ≤ (r:ℝ) := by
    calc
      _ ≤ ∑ s, ∑ i, if F i X = s then (1:ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro s _
        have hn (i : Fin r) : 0 ≤ if F i X = s then (1:ℝ) else 0 := by split <;> norm_num
        unfold hitList
        split
        next he =>
          obtain ⟨i,hi⟩ := he
          exact le_trans (le_of_eq (ite_eq_left hi).symm) (Finset.single_le_sum
            (f := fun j ↦ if F j X = s then (1:ℝ) else 0) (fun _ _ ↦ hn _) (Finset.mem_univ i))
        exact Finset.sum_nonneg fun _ _ ↦ hn _
      _ = _ := by rw [Finset.sum_comm]; simp
  refine (div_le_div_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq ?_
  simp [Secret,Bits,div_eq_mul_inv]

theorem fixed_hit (h : ∀ i, LowOnly k (F i)) (s : Secret k) :
    expectation (freshKey s) (hitList k F s) ≤
      expectation ($ᵗ Batch k) (hitList k F s) + overhead M k := by
  let K : Batch k → ProbComp Bool := fun X ↦ pure (decide (∃ i, F i X = s))
  have hk (X : Batch k) : Pr[= true | K X].toReal = hitList k F s X := by
    simp only [K,output,decide_eq_true_eq,hitList]
  have hh (X : Batch k) : Pr[= true | StoredParity.high (cutoff k) K X].toReal = hitList k F s X := by
    have he (y : Body k) : K (X.1,X.2 + stepSize • y) = K X := by
      simp only [K,h _ X y]
    simp only [StoredParity.high,StoredParity.smear,PartialSearch.event,he,expectation_const,hk]
  have ht := StoredParity.high_uniform (cutoff k) K s
    (StoredParity.signal (native k) pub s) (wideRadius k) (retries k)
  unfold ProbComp.boolDistAdvantage at ht
  simp only [PartialSearch.event,hk,hh] at ht
  refine sub_le_iff_le_add'.mp ((le_abs_self _).trans (ht.trans ?_))
  unfold overhead Reduction.loss
  have he : 2 ^ cutoff k ≤ narrowPrecision k + GSWOneCircular.weight k := Nat.le_add_left _ _
  gcongr

theorem low_bound (hk : 3 ≤ k) (G : Algorithm k) (h : ∀ i, LowOnly k (F i))
    (hc : ∀ X, validVec k (table k X) (G (table k X)) → ∃ i, F i X = result k G X) :
    success k G ≤ ((r:ℝ) * (1/2)^N + overhead M k) + ((1/2:ℝ)^k + (1/2:ℝ)^k) := by
  have hu : (expectation ($ᵗ Secret k) fun s ↦ expectation ($ᵗ Batch k) (hitList k F s)) ≤
      (r:ℝ) * (1/2)^N := by
    rw [swap]
    conv_rhs => rw [← expectation_const ($ᵗ Batch k) ((r:ℝ) * (1/2)^N)]
    exact Span.mono_E _ (uniform_hit k F)
  rw [original]
  refine le_trans ?_ (add_le_add (add_le_add hu le_rfl) le_rfl)
  conv_rhs =>
    lhs; rhs; rw [← expectation_const ($ᵗ Secret k) (overhead M k)]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) ((1/2:ℝ)^k + (1/2:ℝ)^k)]
  rw [← expectation_add,← expectation_add]
  apply Span.mono_E
  intro s
  refine le_trans ?_ (add_le_add (fixed_hit k F h s) (unique_bound k hk s))
  rw [← expectation_add]
  apply Span.mono_E
  intro X
  by_cases hv : validVec k (table k X) (G (table k X))
  · by_cases he : uniqueSigns k s X
    · obtain ⟨i,hi⟩ := hc X hv
      have hh : ∃ i, F i X = s := ⟨i,hi.trans (exact_bits k s X _ he hv)⟩
      simp [good,hitList,hv,he,hh]
    simp only [good,hitList,ite_eq_left hv,ite_eq_left he]
    split <;> norm_num
  simp only [good,hitList,ite_eq_right hv]
  split_ifs <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.DigitResponse

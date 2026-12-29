import FormalProof4FHE.LWE.GSWOneCircularHintRankSecurity

/-! # Binary LWE security for weighted averages of joint tests -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HintFeatures
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Sketch (accept)

open PairSyndrome (offset hint other atCoins independent)
open HintBatches (gap fair randomError)

open HintRank (response evaluate)

/-! ## Controlling a weighted average of arbitrarily many efficient tests -/

section
variable {α ι : Type} [Fintype α] [Fintype ι] [Nonempty ι]

theorem bound (c z : α → ι → ℝ) {b δ : ℝ}
    (hc : (𝔼 s, 𝔼 r, c s r ^ 2) ≤ b)
    (hz : ∀ s r, |z s r| ≤ 1) (he : ∀ r, (𝔼 s, |z s r|) ≤ δ) :
    (𝔼 s, |𝔼 r, c s r * z s r|) ≤ Real.sqrt (b*δ) := by
  refine (Finset.expect_le_expect (fun s _ ↦ Finset.abs_expect_le _ _)).trans ?_
  have ht := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : α × ι ↦ |c p.1 p.2|) (fun p ↦ |z p.1 p.2|)
  simp only [← Finset.univ_product_univ, Finset.expect_product, sq_abs] at ht
  simp only [abs_mul]
  refine Real.le_sqrt_of_sq_le (ht.trans (mul_le_mul hc ?_ (by positivity) ?_))
  · rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty fun r _ ↦
      (Finset.expect_le_expect (fun s _ ↦ ?_)).trans (he r)
    rw [← sq_abs,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hz s r)
  exact le_trans (by positivity) hc

end

/-! ## Any fixed efficient feature of the pair has a common conditional bound -/

section
variable (k : ℕ)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "d" => aux k
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "V" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => Table k
local notation "χ" => narrow (FreeSet.index k)
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2) (narrow (FreeSet.index k))
local notation "M" => count k
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)
local notation "Funs" => Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ
local notation "Scores" => Table k → Table k → ℝ

noncomputable def values (F : Funs) : Scores := fun X Y ↦ accept (F X Y)

noncomputable def deviation (t : Rows) (F : Funs) (s : Ks) :=
  evaluate k t (values k F) s

theorem unit (t : Rows) (F : Funs) (s : Ks) : |deviation k t F s| ≤ 1 := by
  let U := offset k t
  let V' := offset k (other k t)
  let D := AnchoredHint.restrictTo (HintBatches.room k) (HintBatches.adjust U V' F)
  have h (X : ProbComp (BatchTranscript R d M)) : score X D ∈ Set.Icc (0:ℝ) 1 :=
    ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
  have he : deviation k t F s =
      score (Tangent.Twin.fixed χ M s) D - score ($ᵗ BatchTranscript R d M) D := by
    unfold D
    rw [HintBatches.actual,HintBatches.uniform]
    rfl
  rw [he,abs_le]
  obtain ⟨ha,hb⟩ := h (Tangent.Twin.fixed χ M s)
  obtain ⟨hc,hd⟩ := h ($ᵗ BatchTranscript R d M)
  constructor <;> linarith

theorem ordinary (t : Rows) {P : Polynomial ℕ} {F : Funs} {δ : ℝ}
    (hf : Mixture pairSig (Function.uncurry F) (P.eval k))
    (hc : cost ((FirstMask.budget P).eval k) δ) :
    (𝔼 s, |deviation k t F s|) ≤ δ := by
  exact HintRank.column k (D := fun _ ↦ F) (P := P) (fun _ ↦ hf) hc t (fun _ ↦ false)

theorem constant (t : Rows) (a : ℝ) : evaluate k t (fun _ _ ↦ a) = 0 := by
  funext s
  change (expectation errs fun _ ↦ expectation errs fun _ ↦
    𝔼 _ : As, 𝔼 _ : As, a) - (𝔼 _ : Tr, 𝔼 _ : Tr, a) = 0
  simp only [Finset.expect_const Finset.univ_nonempty,expectation_const,sub_self]

theorem mixture {ι : Type} [Fintype ι] (t : Rows) (c : ι → ℝ) (F : ι → Funs) (s : Ks) :
    evaluate k t (𝔼 i, c i • values k (F i)) s =
      𝔼 i, c i * deviation k t (F i) s := by
  have he := map_expect ((evaluate k t).restrictScalars ℚ≥0)
    (fun i ↦ c i • values k (F i)) Finset.univ
  simp only [LinearMap.restrictScalars_apply,map_smul] at he
  rw [he,Finset.expect_apply]
  rfl

end

/-! ## A common estimate including independent and matching auxiliary bits -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Rows" => Bits (Nat.choose (aux k) 2)
local notation "Both" => Bits (Nat.choose (aux k) 2) → Table k → Table k → ProbComp Bool
local notation "pairSig" => ExtraSample.inputs (FreeSet.index k) (aux k) (Nat.choose (aux k) 2)
local notation "Funs" => Table k → Table k → ProbComp Bool
local notation "cost" a:arg δ:arg => NativeSpread.SmallCost (modulus (FreeSet.index k)) (aux k) (count k)
  (width (FreeSet.index k)) a (narrow (FreeSet.index k)) δ

def Weighted (D : Both) (a : ℕ) (b : ℝ) :=
  ∀ u : Rows, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι)
    (F : ι → Funs) (c : Ks → ι → ℝ) (e : Ks → ℝ),
    (∀ r, Mixture pairSig (Function.uncurry (F r)) a) ∧
    (𝔼 s, 𝔼 r, c s r ^ 2) ≤ b ∧
    ∀ s, response k D u s = (fun _ _ ↦ e s) + 𝔼 r, c s r • values k (F r)

noncomputable def jointError (t u : Rows) (D : Both) :=
   𝔼 s, |atCoins k s t (hint k s u) D - fair (D (hint k s u))|

theorem fixed {D : Both} {P : Polynomial ℕ} {b δ : ℝ}
    (hd : Weighted k D (P.eval k) b)
    (hc : cost ((FirstMask.budget P).eval k) δ) (t u : Rows) :
    jointError k t u D ≤ Real.sqrt (b*δ) := by
  obtain ⟨ι,_,_,F,c,e,hf,he,h⟩ := hd u
  change (𝔼 s, |evaluate k t (response k D u s) s|) ≤ _
  simp only [h,map_add,constant,zero_add,mixture]
  exact bound c (fun s r ↦ deviation k t (F r) s) he (fun s r ↦ unit k t (F r) s)
    (fun r ↦ ordinary k t (P := P) (hf r) hc)

theorem blind (D : Both) : randomError k D = 𝔼 t, 𝔼 u, jointError k t u D := by
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  unfold jointError
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun s _ ↦
    (PairSyndrome.fresh k s (fun h ↦ |atCoins k s t h D - fair (D h)|)).symm

theorem finite {D : Both} {P : Polynomial ℕ} {b δ : ℝ}
    (hd : Weighted k D (P.eval k) b)
    (hc : cost ((FirstMask.budget P).eval k) δ) :
    gap k D ≤ Real.sqrt (b*δ) + Real.sqrt (b*δ) := by
  refine (HintBatches.bound k D).trans (add_le_add ?_ ?_)
  · exact Finset.expect_le Finset.univ_nonempty fun t _ ↦ fixed k (P := P) hd hc t t
  rw [blind]
  exact Finset.expect_le Finset.univ_nonempty fun t _ ↦
    Finset.expect_le Finset.univ_nonempty fun u _ ↦ fixed k (P := P) hd hc t u

end

end FormalProof4FHE.LWE.GSWOneCircular.HintFeatures

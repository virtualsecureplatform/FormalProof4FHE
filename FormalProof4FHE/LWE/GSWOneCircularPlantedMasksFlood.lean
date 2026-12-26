import FormalProof4FHE.LWE.GSWOneCircularPlantedMasksMatrix

/-! # Centered bounds for both changed rows -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open BoundedMoment
open StoredParity.Circuit
open GSWMixedStoredView
open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWStoredSecurityView
open IntervalCover.Circuit.Gates.Decode
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "M" => count k
local notation "D" => dimension (atRoot k)
local notation "m" => count (atRoot k) + count (atRoot k)

open LeftoverHash (binarySubsetSum)
variable (π : Split k)

local notation "mag" => LatticeCrypto.centeredRepr
local notation "T" => Mask k
local notation "Bdy" => Body k

section

open TFHE.NoiseBounds
def Bounded (A : T) (b : ℕ) := ∀ i j, (mag (A i j)).natAbs ≤ b

theorem force_bound (Z : Fin (blockDim k) → R) (x y : Half k)
    (b : ℕ) (hz : ∀ i, (mag (Z i)).natAbs ≤ b) (i : Fin (blockDim k)) :
    (mag (force Z x y i)).natAbs ≤ (N+1)*b := by
  have hs (t : Half k) :
      (mag (∑ j ∈ Finset.univ.erase i, if t j then Z j else 0)).natAbs ≤ blockDim k * b := by
    refine (centeredRepr_finset_sum_natAbs_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ b fun j _ ↦ ?_).trans ?_
    · split
      · exact hz _
      simp [LatticeCrypto.centeredRepr_eq_valMinAbs]
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))
  have ha : b ≤ (N+1)*b := by rw [Nat.succ_mul]; omega
  by_cases h : x ≠ y
  · rw [force,dite_eq_left h]
    by_cases hi : i = (differing h).val
    · rw [← hi,marked]
      dsimp only
      have hb : blockDim k * b + blockDim k * b ≤ (N+1)*b := by
        rw [dim_formula,Nat.succ_mul,two_mul,add_mul]
        exact Nat.le_add_right _ _
      have ht := ((centeredRepr_sub_natAbs_le _ _).trans
        (Nat.add_le_add (hs x) (hs y))).trans hb
      split
      · rw [LatticeCrypto.centeredRepr_natAbs_neg]
        exact ht
      exact ht
    rw [force_away _ i hi]
    exact (hz _).trans ha
  rw [force,dite_eq_right h]
  exact (hz _).trans ha

theorem plant_bound (A : T) (x y : PairHalf k) (b : ℕ) (ha : Bounded k A b) :
    Bounded k (plant k π x y A) ((N+1)*b) := by
  intro i j
  let φ := Pi.evalAddMonoidHom (fun _ : Fin M ↦ R) j
  change (mag (φ (reset k π (fun t ↦ A t) x y i))).natAbs ≤ _
  rw [reset_map,reset]
  cases π.symm i
  · exact force_bound k (fun t ↦ A (π (.inl t)) j) _ _ b (fun t ↦ ha _ _) _
  exact force_bound k (fun t ↦ A (π (.inr t)) j) _ _ b (fun t ↦ ha _ _) _

def smallBound (j : ℕ) :=
  padding j * (1 + (count (atRoot j)+count (atRoot j))*narrowPrecision (atRoot j))

def drift (j : ℕ) := (dimension j+1)*smallBound j

theorem small_bound (hk : atRoot k ≤ k) (h : Subsets k) (c : Low k)
    (E : Err k) (he : E ∈ support (matrixErrorSampler N (m) (narrow (atRoot k)))) :
    Bounded k (smallPart k h c E) (smallBound k) := by
  have hb (i : Fin N) (j : Fin (m)) : (mag (E i j)).natAbs ≤ narrowPrecision (atRoot k) := by
    unfold matrixErrorSampler at he
    rw [support_map] at he
    obtain ⟨z,hz,rfl⟩ := he
    exact narrow_support_bound _ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ z hz i) j)
  intro i j
  rw [smallPart_apply k hk,smallBound,mul_add,mul_one]
  refine (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add ?_ ?_)
  · exact (centeredRepr_natCast_natAbs_le _).trans (c i j).val_lt.le
  exact (high_bound _ _).trans (Nat.mul_le_mul_left _ (Recycle.mix_bound _ _ (hb i) h j))

end

/-! ## Absorbing the two perturbations at different radii -/

section

local notation "L" => GSWOneCircular.weight k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
noncomputable def overheadPoly : Polynomial ℕ :=
  (size+1)*((size+1)*(1+(rowPolynomial+rowPolynomial)*(Polynomial.X+1)^4)+1)

def limit (j : ℕ) :=
  (dimension j + 1) * (drift j * radius j + GSWOneCircular.weight j)

noncomputable def fee (j : ℕ) :=
  Reduction.loss (count j) (wideRadius j) (retries j) (limit j)

theorem padding_scale (hk : atRoot k ≤ k) : padding k * radius k ≤ L := by
  have ht : width (atRoot k) ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hu : 4 * scale k ≤ width (atRoot k) :=
    (square_bound k).trans (Nat.pow_le_pow_left (Nat.le_succ _) 2)
  unfold padding radius GSWOneCircular.weight
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change width k - width (atRoot k) + scale k ≤ width k - 2*scale k
  omega

theorem limit_bound (hk : atRoot k ≤ k) :
    limit k ≤ (overheadPoly.eval k + 1) * (narrowPrecision k + L) := by
  have hc : count (atRoot k) ≤ count k := by
    simpa only [rowPolynomial_eval] using poly_mono rowPolynomial hk
  have hb : narrowPrecision (atRoot k) ≤ narrowPrecision k :=
    Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  refine le_trans ?_ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_add_left L (narrowPrecision k)))
  have he : overheadPoly.eval k = (N+1)*((N+1)*(1+(M+M)*narrowPrecision k)+1) := by
    simp only [overheadPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
      Polynomial.eval_X,Polynomial.eval_one,size_eq,rowPolynomial_eval]
    rfl
  rw [limit,he]
  conv_rhs =>
    rw [mul_assoc]
    rhs
    rw [add_mul,one_mul]
    lhs
    rw [mul_assoc]
  refine Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ _)
  rw [drift,smallBound,mul_assoc,mul_right_comm (padding k),mul_comm (padding k * _)]
  exact Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.add_le_add_left (Nat.mul_le_mul (Nat.add_le_add hc hc) hb) _)
      (padding_scale k hk))

theorem fee_small : negligible (fun j ↦ ENNReal.ofReal (fee j)) := by
  let f (j : ℕ) := if atRoot j ≤ j then limit j else 0
  have hb (j : ℕ) : f j ≤ (overheadPoly.eval j + 1) *
      (narrowPrecision j + GSWOneCircular.weight j) := by
    unfold f
    split
    · exact limit_bound j (by assumption)
    · exact Nat.zero_le _
  refine negligible_of_eventuallyLE ?_ (GSWOneCircular.Mask.Transport.Flood.loss_negligible
    f overheadPoly hb)
  filter_upwards [smaller] with j hj
  simp only [f,fee,ite_eq_left hj,le_refl]

theorem limit_le (b : ℕ) (hb : b ≤ drift k + L) : N*b ≤ limit k := by
  refine Nat.mul_le_mul (Nat.le_succ _) (hb.trans (Nat.add_le_add_right ?_ _))
  exact Nat.le_mul_of_pos_right _ (by unfold radius; positivity)

theorem limit_scale : drift k * radius k ≤ limit k :=
  (Nat.le_add_right _ L).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem row_charge : Reduction.loss M L (retries k) (drift k) ≤ fee k := by
  have hr : (1:ℝ) ≤ radius k := by exact_mod_cast (Nat.one_le_two_pow (n := scale k))
  have hb : (drift k : ℝ) * radius k ≤ limit k := by exact_mod_cast limit_scale k
  rw [fee,Reduction.loss,Reduction.loss,wideRadius,Nat.cast_mul]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply add_le_add_left
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ (drift k : ℝ) * radius k * (2 * L + 1) := by
      nlinarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) (drift k))]
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

theorem scaled_small : negligible (fun j ↦ ENNReal.ofReal ((dimension j : ℝ) * fee j)) := by
  simpa only [size_eq] using scaled size fee_small

end

/-! ## Total variation bounds for mask and body shifts -/

section

local notation "L" => GSWOneCircular.weight k
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
def blur (j : ℕ) := matrixErrorSampler (dimension j) (count j)
  (UniformInterval.sample (modulus j) (GSWOneCircular.weight j) (retries j))

theorem blur_bound (A : T) (ha : A ∈ support (blur k)) : Bounded k A L := by
  intro i j
  unfold blur matrixErrorSampler at ha
  rw [support_map] at ha
  obtain ⟨z,hz,rfl⟩ := ha
  exact UniformInterval.sample_support_centered_bound _ _ _ _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ z hz i) j)

theorem row_distance (v : Bdy) (hv : ∀ j, (mag (v j)).natAbs ≤ drift k) :
    FiniteProduct.addShiftDistance
      (ProbComp.sampleIID M (UniformInterval.sample (modulus k) L (retries k))) v ≤ fee k := by
  refine le_trans (FiniteProduct.tvDist_add_fin_mOfFn_le_sum M
    (UniformInterval.sample (modulus k) L (retries k)) v) (le_trans ?_ (row_charge k))
  refine le_trans (b := ∑ _ : Fin M, ((drift k : ℝ) / (2 * L + 1) +
    2 * (1 / 2 : ℝ) ^ retries k)) ?_ (by simp [Reduction.loss,mul_add])
  refine Finset.sum_le_sum fun j _ ↦ (UniformInterval.sample_shift_le_centered _ _ _ _).trans ?_
  have hh := hv j
  gcongr

theorem mask_flood (A D' : T) (hd : Bounded k D' (drift k)) (K : T → ProbComp Bool) :
    tvDist (blur k >>= fun Z ↦ K (A+D'+Z))
      (blur k >>= fun Z ↦ K (A+Z)) ≤ (N : ℝ) * fee k := by
  let F := fun Y : Fin N → Bdy ↦ K (A+Matrix.of Y)
  have hi := FiniteProduct.tvDist_add_fin_mOfFn_le_sum N
    (ProbComp.sampleIID M (UniformInterval.sample (modulus k) L (retries k))) (fun i ↦ D' i)
  have hb := (tvDist_bind_right_le F _ _).trans hi
  refine le_trans ?_ (le_trans (Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ row_distance k (D' i) (hd i)) (by simp : (∑ _ : Fin N, fee k) ≤ (N:ℝ) * fee k))
  simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,F] at hb
  simp only [blur,matrixErrorSampler,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,
    add_assoc]
  exact hb

theorem body_flood (s : Bits N) (b : Bdy) (A : T) (ha : Bounded k A (drift k + L))
    (K : Bdy → ProbComp Bool) :
    tvDist (ProbComp.sampleIID M (fresh k) >>= fun e ↦ K (b + binaryEmbed s ᵥ* A + e))
      (ProbComp.sampleIID M (fresh k) >>= fun e ↦ K (b + e)) ≤ fee k :=
  Affine.Lossy.flood _ _ (limit k) _ _ (fun j ↦ (inner_bound s A _ ha j).trans
    (limit_le k _ le_rfl)) K

end

end FormalProof4FHE.LWE.GSWOneCircular.PlantedMasks

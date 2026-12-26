import FormalProof4FHE.LWE.GSWOneCircularNativePadUniform
import FormalProof4FHE.LWE.GSWOneCircularNativeHybridSecurity

/-! # The linear hint comparison with intermediate noise -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeDouble
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativePad (base depth length Sample Test Fits Efficient markBatch masked hint input encode
  slice offset test trial transform error convert given missing rate overhead)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split)
open NativeBias (uniform_average iid_average)

/-! ## A noise scale between the two comparisons -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "b" => GSWOneCircular.weight k
local notation "D" => base k
local notation "idx" => atRoot k
local notation "scaleOK" => (atRoot k ≤ k)
local notation "mag" => LatticeCrypto.centeredRepr

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-- The proof batch has room to absorb the column compression even
after accounting for the largest multiplier in the conversion. -/
def radius := padding k * 2^idx

def noise := UniformInterval.sample (modulus k) (radius k) (retries k)

theorem enough (hk : scaleOK) : D * radius k ≤ b := by
  have h1 : width idx ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have h2 : 4*scale k + idx ≤ width idx := by
    have h3 := square_bound k
    change 4*(k+1)+idx ≤ (idx+1)^2
    nlinarith
  unfold radius padding base GSWOneCircular.weight
  rw [← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide)
    (show 2*scale k + (width k-width idx+idx) ≤ width k-2*scale k by omega)

theorem supported (e : Body) (he : e ∈ support (ProbComp.sampleIID M (noise k))) (i : Fin M) :
    (mag (e i)).natAbs ≤ radius k :=
  UniformInterval.sample_support_centered_bound _ _ _ _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he i)

noncomputable def tax (i : ℕ) :=
  Reduction.loss (count i) (radius i) (retries i) (NativeBias.movement i)

noncomputable def price : Polynomial ℕ := size + (size*(Polynomial.X+1)^4 + size)

theorem movement_price (hk : scaleOK) :
    NativeBias.movement k ≤ padding k * price.eval k := by
  have hd : dimension idx ≤ N := by simpa only [size_eq] using poly_mono size hk
  have hn : narrowPrecision idx ≤ narrowPrecision k :=
    Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  rw [NativeBias.movement,NativeBias.radiusCost,mul_comm N,← mul_add]
  simp only [price,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_one,
    Polynomial.eval_X,size_eq]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.add_le_add
    (Nat.mul_le_mul_left _ hn) hd) _)

theorem tax_bound (hk : scaleOK) : tax k ≤
    (((rowPolynomial*(price+2)).eval k:ℕ):ℝ) * (1/2:ℝ)^idx := by
  have hu : 0 < (padding k:ℝ) := by unfold padding; positivity
  have hw : (NativeBias.movement k:ℝ) ≤ (padding k:ℝ) * ((price.eval k:ℕ):ℝ) := by
    exact_mod_cast movement_price k hk
  have ht : (1/2:ℝ)^retries k ≤ (1/2:ℝ)^idx :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (hk.trans (parameter_le_retries k))
  rw [tax,Reduction.loss,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ht (by norm_num))
  calc
    _ ≤ ((padding k:ℝ) * ((price.eval k:ℕ):ℝ)) / (radius k:ℝ) :=
      (div_le_div_of_nonneg_right hw (by positivity)).trans
        (div_le_div_of_nonneg_left (by positivity)
          (by simp only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]; positivity)
          (by linarith [Nat.cast_nonneg (α := ℝ) (radius k)]))
    _ = _ := by
      simp only [radius,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow]
      field_simp

theorem tax_small : negligible (fun i ↦ ENNReal.ofReal (tax i)) := by
  refine negligible_of_eventuallyLE ?_ (scaled (rowPolynomial*(price+2))
    (index_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [smaller] with i hi
  exact ENNReal.ofReal_le_ofReal (tax_bound i hi)

end

/-! ## Uniform conversion from the auxiliary batch at the intermediate scale -/

section

variable (k : ℕ)
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "Kp" => Bits (length k)
local notation "Vec" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Low" => Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (base k))
local notation "tape" => ProbComp.sampleIID (count k) (noise k)
local notation "scaleOK" => (atRoot k ≤ k)
local notation "Weights" => Bits (dimension k) → Bits (dimension k)

open NativePad (outputMask freshAt output_uniform fresh_eq small_of_radius trial_bound_of_small)

def sample (x : Weights) : ProbComp (NativePad.Sample k) := do
  let s ← $ᵗ Ks
  let t ← $ᵗ Kp
  let C ← $ᵗ (Cmat)
  let A ← $ᵗ Mask
  let e ← tape
  return (input k s t A e,C,hint k C t (x s))

/-- This row of the response table fixes the unmarked batch. -/
noncomputable def response (F : Test k) (X : Obs) (t : Kp) (C : Cmat) (h : Vec) :=
  Pr[= true | NativePad.offset k F t C h X].toReal

noncomputable def table (F : Test k) (X : Obs) (x : Ks) :=
  𝔼 t, 𝔼 C, response k F X t C (hint k C t x)

def raw (s : Ks) := Tangent.Twin.fixed (noise k) M s

noncomputable def point (s : Ks) (G : Obs → ℝ) :=
  𝔼 A : Mask, expectation tape fun e ↦ G (encode k s A e)

theorem sample_eq (F : Test k) (x : Weights) :
    score (sample k x) F = 𝔼 s, point k s (fun X ↦ table k F X (x s)) := by
  simp only [score,sample,point,table,input,NativePad.offset,response,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
    bind_assoc,expectation_pure]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp_rw [HelperEntropy.exchange]
  conv_rhs => rw [Finset.expect_comm]
  exact Finset.expect_congr rfl fun _ _ ↦ by rw [Finset.expect_comm]

theorem conversion (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) (s x : Ks) :
    |point k s (fun X ↦ table k (test k d) X x) - observe k d s x| ≤ rate k := by
  let H := fun (A : Mask) (_e : Body) (_t : Kp) (C : Cmat) (L : Low) ↦
    freshAt k d s x (outputMask k C x A L)
  have hv : observe k d s x =
      𝔼 A, expectation tape (fun e ↦ 𝔼 t, 𝔼 C, 𝔼 L, H A e t C L) := by
    simp only [H,expectation_const]
    rw [Finset.expect_comm]
    simp_rw [Finset.expect_comm (s := (Finset.univ : Finset Mask))
      (t := (Finset.univ : Finset (Cmat))), output_uniform k (by omega : 1 ≤ k)]
    simp [fresh_eq,Finset.expect_const Finset.univ_nonempty]
  rw [hv]
  unfold point table
  refine uniform_average _ _ fun A ↦ iid_average _ _ _ fun e he ↦
    uniform_average _ _ fun t ↦ uniform_average _ _ fun C ↦ ?_
  simp only [response,NativePad.offset,test,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine uniform_average _ _ fun L ↦ trial_bound_of_small k hk' d s x t C A e L ?_
  have hn : 0 < narrowPrecision k := by unfold narrowPrecision scale; positivity
  exact small_of_radius k ((enough k hk).trans (Nat.le_mul_of_pos_right _ hn))
    hk' C s x e (supported k e he) L

theorem comparison (hk : scaleOK) (hk' : 4 ≤ k) (d : offer) (x : Weights) :
    |score (sample k x) (test k d) - 𝔼 s, observe k d s (x s)| ≤ rate k := by
  rw [sample_eq]
  exact uniform_average _ _ fun s ↦ conversion k hk hk' d s (x s)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeDouble

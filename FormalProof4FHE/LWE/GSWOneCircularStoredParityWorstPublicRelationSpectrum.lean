import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationSingleError
import FormalProof4FHE.LWE.GSWOneCircularStoredParityTrace
import FormalProof4FHE.LWE.GSWOneCircularSearchEnergy

/-! # Exponential rank bound for a predictor of one fresh public error bit -/
open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError.Spectrum
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => EuclideanSpace ℝ (Secret k)

open Disclosure.Selective.Counts (nearby permute_event permute_lower slack slack_small)
open ErrorBits (parity parity_val)
local notation "W" => width k
local notation "freshKey" => fixedRealView (p := pub) (native k) (fresh k)


local notation "gen" => keygen (n := N) (p := pub) (native k) (fresh k)
local notation "U" => Fin N → Span.F₂

variable (j : Fin (publicSamples k)) (D : View k → Bool)

open Correction.Affine.Digits (Conditional.mean Conditional.draw)
open Correction.Affine.Digits
open Tangent.Clique.Direct.Reorder.Block.Diagonal (project)
local notation "avg" => Conditional.mean k

theorem character (s u : Secret k) :
    Parity.walsh s u = Parity.bitSign (Query.label s u) := by
  have he (b : Bool) : Parity.bitSign b = (-1:ℤ) ^ (if b then 1 else 0 : ℕ) := by
    cases b <;> rfl
  have ht : Parity.walsh s u = (-1:ℤ)^Query.overlap s u := by
    simp only [Parity.walsh,he,Query.overlap,Finset.prod_pow_eq_pow_sum]
  rw [ht,Query.label]
  generalize Query.overlap s u = n
  have hm : (-1:ℤ)^n = (-1:ℤ)^(n%2) := by
    conv_lhs => rw [← Nat.mod_add_div n 2,pow_add,pow_mul]
    norm_num
  rw [hm]
  rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h,Parity.bitSign]

noncomputable def reply (v : View k) (u : Secret k) : ℝ :=
  Parity.bitSign (D (save (raw k v + offset k j u)))

noncomputable def transform : (Secret k → ℝ) →ₗ[ℝ] V where
  toFun f := WithLp.toLp 2 (fun s ↦ 𝔼 u, (Parity.walsh s u : ℝ) * f u)
  map_add' f g := by
    ext s
    simp [mul_add,Finset.expect_add_distrib]
  map_smul' a f := by
    ext s
    simp only [PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    simp_rw [mul_left_comm _ a,Finset.mul_expect]

theorem bias_eq (v : View k) (s : Secret k) :
    Span.bias (oracle k j D v) (Query.form s) = transform k (reply k j D v) s := by
  unfold Span.bias Span.meanVote
  rw [Span.bind_E,SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  symm
  change (𝔼 u, (Parity.walsh s u : ℝ) * reply k j D v u) = _
  refine Fintype.expect_equiv (Query.vectors N) _ _ fun u ↦ ?_
  simp only [Span.agreement,oracle,Equiv.symm_apply_apply,map_pure,expectation_pure,
    Query.form_label,reply,character]
  cases Query.label s u <;> cases D (save (raw k v + offset k j u)) <;>
    norm_num [Span.code,Span.vote,Parity.bitSign]

theorem energy (v : View k) :
    (𝔼 s, (transform k (reply k j D v) s)^2) = 1 / (2:ℝ)^N := by
  have ht (u : Secret k) : (reply k j D v u)^2 = 1 := by
    unfold reply Parity.bitSign
    split <;> norm_num
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    Fintype.expect_eq_sum_div_card,SearchFiber.parseval,ht]
  simp [Secret,Bits]


abbrev Table (n : ℕ) := Secret n → Secret n → ℝ

noncomputable def responses (x : Batch k) : Table k :=
  fun s ↦ reply k j D (Conditional.draw k s x)

noncomputable def rank (B : Table k) :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range B))

noncomputable def diagonal (x : Batch k) (B : Table k) :=
  𝔼 s : Secret k, sign k (noise k j s (raw k (Conditional.draw k s x))) *
    transform k (B s) s

theorem average_eq :
    average k j D = avg (fun x ↦ diagonal k j x (responses k j D x)) := by
  rw [average,expectation_congr_evalDist
    (keygen_realView_evalDist (n := N) (p := pub) (native k) (fresh k))]
  simp only [Span.bind_E,expectation_pure,fixedRealView,GSWBinaryRandomization.realView]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  have he (s : Secret k) : (expectation ($ᵗ Mask k) fun A ↦
      expectation (ProbComp.sampleIID M (fresh k)) fun e ↦ corr k j D (save (keyData k s A e)) s) =
      avg (fun x ↦ corr k j D (Conditional.draw k s x) s) := by
    rw [Conditional.expand]
    simp only [keyData,StoredParity.center,Conditional.draw,add_right_comm]
  change (𝔼 s : Secret k, expectation ($ᵗ Mask k) fun A ↦
      expectation (ProbComp.sampleIID M (fresh k)) fun e ↦ corr k j D (save (keyData k s A e)) s) = _
  simp_rw [he]
  simp only [corr,bias_eq,diagonal,responses,Conditional.mean,Finset.expect_sum_comm,
    ← Finset.mul_expect]

def Bounded (B : Table k) := ∀ s u, |B s u| ≤ 1

theorem mass (f : Secret k → ℝ) (hf : ∀ u, |f u| ≤ 1) :
    (𝔼 s, (transform k f s)^2) ≤ 1 / (2:ℝ)^N := by
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    Fintype.expect_eq_sum_div_card,SearchFiber.parseval]
  have ht : (∑ u, (f u)^2) ≤ ∑ _ : Secret k, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro u _
    nlinarith [abs_le.mp (hf u)]
  refine le_trans (div_le_div_of_nonneg_right
    (div_le_div_of_nonneg_right ht (by positivity)) (by positivity)) ?_
  simp [Secret,Bits]

theorem diagonal_bound (x : Batch k) (B : Table k) (hb : Bounded k B) :
    (diagonal k j x B)^2 ≤ (rank k B : ℝ) * (1 / (2:ℝ)^N) := by
  let L := (Submodule.span ℝ (Set.range B)).map (transform k)
  have he (s : Secret k) : project L (transform k (B s)) = transform k (B s) :=
    congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_,⟨B s,Submodule.subset_span (Set.mem_range_self s),rfl⟩⟩ : L))
  have ha := Tangent.Clique.Direct.Reorder.Block.Diagonal.average
    (fun _ : Unit ↦ L) (fun _ s ↦ transform k (B s))
  simp only [Finset.expect_const Finset.univ_nonempty,he] at ha
  have hs (y : R) : |sign k y| = 1 := by
    unfold sign Span.vote
    split <;> norm_num
  have hh : |diagonal k j x B| ≤ 𝔼 s, |transform k (B s) s| := by
    apply (Finset.abs_expect_le _ _).trans
    exact Finset.expect_le_expect fun s _ ↦ by rw [abs_mul,hs,one_mul]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans (ha.trans ?_)
  have hr : Module.finrank ℝ L ≤ rank k B := Submodule.finrank_map_le _ _
  exact mul_le_mul (Nat.cast_le.mpr hr)
    (Finset.expect_le Finset.univ_nonempty fun s _ ↦ mass k _ (hb s))
    (Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    (Nat.cast_nonneg _)


noncomputable def distance (A B : Table k) := 𝔼 s, 𝔼 u, |A s u - B s u|

theorem stable (x : Batch k) (A B : Table k) :
    |diagonal k j x A - diagonal k j x B| ≤ distance k A B := by
  rw [diagonal,diagonal,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  have hs (y : R) : |sign k y| = 1 := by
    unfold sign Span.vote
    split <;> norm_num
  rw [← mul_sub,abs_mul,hs,one_mul]
  simp only [transform,LinearMap.coe_mk,AddHom.coe_mk,PiLp.toLp_apply,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun u _ ↦ ?_)
  rw [← mul_sub,abs_mul]
  rcases Parity.unit s u with h|h <;> simp [h]

variable (B : Batch k → Table k)

noncomputable def cost := avg fun x ↦ (rank k (B x) : ℝ)

theorem approximation (A : Batch k → Table k) (hb : ∀ x, Bounded k (B x)) :
    |avg (fun x ↦ diagonal k j x (A x))| ≤ Real.sqrt (cost k B * (1 / (2:ℝ)^N)) + (avg fun x ↦ distance k (A x) (B x)) := by
  let f := fun x ↦ diagonal k j x (B x)
  have ht : |avg f| ≤ Real.sqrt (cost k B * (1 / (2:ℝ)^N)) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    refine (Trace.square k f).trans ((Trace.mono k (fun x ↦ diagonal_bound k j x _ (hb x))).trans_eq ?_)
    simp only [cost,Conditional.mean,Finset.sum_mul,mul_assoc]
  have he : |avg (fun x ↦ diagonal k j x (A x)) - avg f| ≤ (avg fun x ↦ distance k (A x) (B x)) := by
    unfold Conditional.mean
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    have hw : 0 ≤ Conditional.weight k x := mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [← mul_sub,abs_mul,abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (stable k j x _ _) hw
  linarith only [ht,he,abs_sub_abs_le_abs_sub (avg (fun x ↦ diagonal k j x (A x))) (avg f)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.SingleError.Spectrum

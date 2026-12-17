import FormalProof4FHE.LWE.GSWOneCircularStoredParityAffine
import FormalProof4FHE.LWE.GSWOneCircularSidonProbability

/-! # Limits on affine couplings even with different native error tapes -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWQuadraticPreimageGSW
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto TFHE.NoiseBounds

def high (k : ℕ) : Fin (native k).levels :=
  ⟨scale k ^ 2 - 1, by change scale k ^ 2 - 1 < scale k ^ 2
                       have : 0 < scale k ^ 2 := by unfold scale; positivity
                       omega⟩

def W (k : ℕ) := 2 ^ (high k).val

theorem half (k : ℕ) : 2 * W k = modulus k := by
  have : 0 < scale k ^ 2 := by unfold scale; positivity
  unfold W high modulus
  simp only [← pow_succ', Nat.sub_add_cancel this]

theorem room (k : ℕ) (hk : 4 ≤ k) : 4 * (wideRadius k + wideRadius k) < W k := by
  have h : 32 ≤ 2 ^ scale k := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ scale k by unfold scale; omega)
  have hu := Nat.mul_le_mul_right (wideRadius k) h
  rw [radius_eq k (by omega), ← half k] at hu
  have hp : 0 < W k := by unfold W; positivity
  omega

def slot (k : ℕ) (i j : Fin (dimension k)) : Fin (count k) :=
  Fin.natAdd (publicSamples k) (selfKeyColumn i j.succ (high k))

theorem column (k : ℕ) (s : Secret k) (i j : Fin (dimension k)) (h : i ≠ j) :
    cross k s (slot k i j) =
      -((W k : ZMod (modulus k)) * binaryEmbed s i * binaryEmbed s j) := by
  simp [cross,slot,Layout.cross,quadratic,fullLayout,selfKeyLayout,encryptedIndex,
    h.symm,TFHE.Gadget.Base.gadget,dotProduct,mulVec,mul_ite,W]
  rw [show (native k).base = 2 from rfl]
  push_cast
  ring

def table (k : ℕ) (z : Batch k) : Sidon.Table (modulus k) (dimension k) :=
  fun i j ↦ (fun r ↦ (z.1 - (genuine k).1) r (slot k i j), z.2 (slot k i j))

def valid (k : ℕ) (x : Sample k) : Prop :=
  ∀ c, (centeredRepr (x.2.2 c - vecMul (binaryEmbed x.1) x.2.1 c)).natAbs ≤ wideRadius k

def shiftedBy (k : ℕ) (x : Sample k) (z : Batch k) : Sample k :=
  (x.1, x.2 + applyShift k z x.1)

def nativeValid (k : ℕ) (x : Sample k) : Prop :=
  valid k (x.1,x.2 - actual k x)

def fits (k : ℕ) (z : Batch k) (s : Secret k) :=
  Sidon.Good (W k) (wideRadius k + wideRadius k) (table k z) s

theorem necessary (k : ℕ) (x : Sample k) (z : Batch k) (hx : valid k x)
    (hy : nativeValid k (shiftedBy k x z)) : fits k z x.1 := by
  intro i j hij
  let c := slot k i j
  have ha : (actual k x).2 c = vecMul (binaryEmbed x.1) (genuine k).1 c -
      (W k : ZMod (modulus k)) * binaryEmbed x.1 i * binaryEmbed x.1 j := by
    rw [split_signal]
    simp only [applyShift,Prod.snd_add,Pi.add_apply,column k x.1 i j hij,c]
    simp [genuine,sub_eq_add_neg]
  have ht : Product.value (binaryEmbed x.1) (table k z i j) =
      z.2 c + vecMul (binaryEmbed x.1) (z.1 - (genuine k).1) c := rfl
  unfold Sidon.err
  rw [ht,vecMul_sub,Pi.sub_apply]
  have hh := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hy c) (hx c))
  have he : actual k (shiftedBy k x z) = actual k x := rfl
  rw [he] at hh
  simp only [shiftedBy,Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,applyShift,
    add_zero,Pi.sub_apply,Pi.add_apply,ha] at hh
  have hz : (actual k x).1 = 0 := rfl
  rw [hz,sub_zero] at hh
  convert hh using 3
  abel

theorem valid_source (k : ℕ) (x : Sample k) (hx : x ∈ support (source k)) :
    valid k x := by
  simp only [source,Pair.instanceDraw,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hx
  obtain ⟨s,_,A,_,e,he,rfl⟩ := hx
  intro j
  simp only [Pi.add_apply,add_sub_cancel_left]
  exact fresh_bound k _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he j)

theorem forced (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (hk : evalDist (simulate k K) = evalDist (target k))
    (x : Sample k) (hx : x ∈ support (source k)) (z : Batch k) (hz : z ∈ support (K x)) :
    fits k z x.1 := by
  have hy : shiftedBy k x z ∈ support (simulate k K) := by
    simp only [simulate,mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
    exact ⟨x,hx,z,hz,rfl⟩
  rw [support_eq_of_evalDistEq (evalDistEq_iff_evalDist_eq.mpr hk),target,support_map,Set.mem_image] at hy
  refine necessary k x z (valid_source k x hx) ?_
  obtain ⟨u,hu,he⟩ := hy
  rw [← he]
  unfold nativeValid
  have ha : actual k (u.1,u.2 + actual k u) = actual k u := rfl
  rw [ha,add_sub_cancel_right]
  exact valid_source k u hu

open scoped Classical

noncomputable def hit (k : ℕ) (z : Batch k) (x : Sample k) : ℝ :=
  if fits k z x.1 then 1 else 0

theorem hits (k : ℕ) (hk : 4 ≤ k) (z : Batch k) :
    expectation (source k) (hit k z) ≤
      ((Nat.sqrt (3^dimension k) + 1 : ℕ) : ℝ) / (2:ℝ)^dimension k := by
  let S := Finset.univ.filter (fits k z)
  have hc : S.card ≤ Nat.sqrt (3^dimension k) + 1 := by
    simpa only [Fintype.card_unit,one_mul] using Sidon.menu (half k).le (room k hk)
      (fun _ : Unit ↦ table k z) S (fun _ h ↦ ⟨(),(Finset.mem_filter.mp h).2⟩)
  simp only [source,Pair.instanceDraw,Span.bind_E,expectation_pure,hit]
  let H : Secret k → ℝ := fun s ↦ if fits k z s then 1 else 0
  have he (s : Secret k) : expectation (ProbComp.sampleIID (count k) (fresh k))
      (fun _ ↦ H s) = H s := expectation_const _ _
  let A := Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k))
  have hm (s : Secret k) : expectation ($ᵗ A) (fun _ ↦ H s) = H s := expectation_const _ _
  change expectation ($ᵗ Secret k) (fun s ↦ expectation ($ᵗ A)
    (fun _ ↦ expectation (ProbComp.sampleIID (count k) (fresh k)) (fun _ ↦ H s))) ≤ _
  simp_rw [he,hm]
  unfold H Secret
  rw [SquaredBias.expectation_uniform_eq_sum_div]
  simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  rw [mul_one]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

theorem exponential {n k b : ℕ} (hb : b = k+1) (hn : 5*b ≤ n) :
    ((Nat.sqrt (3^n) + 1 : ℕ) : ℝ) / (2:ℝ)^n ≤ (1/2:ℝ)^k := by
  have he : 3^n ≤ (2^(n-b))^2 := by
    let m := n - 5*b
    have heq : n = 5*b + m := by unfold m; omega
    rw [show n-b = 4*b + m by omega]
    conv_lhs => rw [heq]
    rw [pow_add, pow_mul, pow_add, pow_mul, mul_pow, ← pow_mul ((2:ℕ)^4) b 2, Nat.mul_comm b 2, pow_mul ((2:ℕ)^4) 2 b,
      ← pow_mul (2:ℕ) m 2, Nat.mul_comm m 2, pow_mul (2:ℕ) 2 m]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (Nat.pow_le_pow_left (by decide) _)
  have hh : Nat.sqrt (3^n) + 1 ≤ 2^(n-b) * 2 := by
    have h := Nat.sqrt_le_sqrt he
    rw [Nat.sqrt_eq'] at h
    have : 0 < 2^(n-b) := by positivity
    omega
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h : (Nat.sqrt (3^n) + 1) * 2^k ≤ 2^n := by
    refine (Nat.mul_le_mul_right _ hh).trans ?_
    rw [← pow_succ,← pow_add,show n-b+1+k = n by omega]
  exact_mod_cast h

theorem small (k : ℕ) (hk : 4 ≤ k) (z : Batch k) :
    expectation (source k) (hit k z) ≤ (1/2:ℝ)^k := by
  refine (hits k hk z).trans (exponential rfl ?_)
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  rw [hn,show 5 = 1+4 by decide,pow_add,pow_one]
  have hp : 5 ≤ scale k ^ 4 := (show 5 ≤ scale k by unfold scale; omega).trans
    (Nat.le_self_pow (by decide) _)
  unfold scale at *
  nlinarith

noncomputable def shared (k : ℕ) (K : Sample k → ProbComp (Batch k))
    (μ : ProbComp (Batch k)) (B : ℕ) :=
  expectation (source k) fun x ↦ ∑ z,
    min Pr[= z | K x].toReal ((B:ℝ) * Pr[= z | μ].toReal)

theorem limit (k : ℕ) (hk : 4 ≤ k) (K : Sample k → ProbComp (Batch k))
    (hl : evalDist (simulate k K) = evalDist (target k))
    (μ : ProbComp (Batch k)) (B : ℕ) :
    shared k K μ B ≤ (B:ℝ) * (1/2:ℝ)^k := by
  have ha : expectation (source k) (fun x ↦ expectation μ (fun z ↦ hit k z x)) ≤
      (1/2:ℝ)^k := by
    have he : expectation (source k) (fun x ↦ expectation μ (fun z ↦ hit k z x)) =
        expectation μ (fun z ↦ expectation (source k) (hit k z)) := by
      unfold expectation
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun x _ ↦ mul_left_comm _ _ _
    rw [he,← expectation_const μ ((1/2:ℝ)^k)]
    exact Span.mono_E _ (small k hk)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg B))
  rw [← expectation_const_mul]
  unfold shared expectation
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hx : x ∈ support (source k)
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    dsimp only
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    by_cases hz : z ∈ support (K x)
    · rw [hit,ite_eq_left (forced k K hl x hx z hz),mul_one]
      exact min_le_right _ _
    refine (min_le_left _ _).trans ?_
    rw [probOutput_eq_zero_of_not_mem_support hz,ENNReal.toReal_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ENNReal.toReal_nonneg
      (by unfold hit; split <;> norm_num))
  · simp [probOutput_eq_zero_of_not_mem_support hx]

theorem negligible_shared (K : ∀ k, Sample k → ProbComp (Batch k))
    (hl : ∀ k, evalDist (simulate k (K k)) = evalDist (target k))
    (μ : ∀ k, ProbComp (Batch k)) (Q : Polynomial ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (shared k (K k) (μ k) (Q.eval k))) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible Q)
  filter_upwards [Filter.eventually_ge_atTop 4] with k hk
  refine (ENNReal.ofReal_le_ofReal (limit k hk (K k) (hl k) (μ k) (Q.eval k))).trans ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem loss (k : ℕ) (hk : 4 ≤ k) (K : Sample k → ProbComp (Batch k))
    (hl : evalDist (simulate k K) = evalDist (target k))
    (μ : ProbComp (Batch k)) (B : ℕ) (f : ∀ k, Guess k) :
    0 ≤ wins k (f k) - excess f k K μ B ∧
      wins k (f k) - excess f k K μ B ≤ (B:ℝ) * (1/2:ℝ)^k := by
  rw [← exact_law f k K hl,decompose f k K μ B,add_sub_cancel_right]
  have hp (x : Sample k) (z : Batch k) :
      0 ≤ min Pr[= z | K x].toReal ((B:ℝ) * Pr[= z | μ].toReal) :=
    le_min ENNReal.toReal_nonneg (mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  constructor
  · unfold overlap expectation
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg
      (Finset.sum_nonneg fun z _ ↦ mul_nonneg (hp x z) (Affine.nonneg f k x z))
  refine le_trans ?_ (limit k hk K hl μ B)
  apply Span.mono_E
  intro x
  refine Finset.sum_le_sum fun z _ ↦ mul_le_of_le_one_right (hp x z) ?_
  unfold response reward
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity

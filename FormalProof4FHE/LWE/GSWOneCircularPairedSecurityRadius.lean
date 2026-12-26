import FormalProof4FHE.LWE.GSWOneCircularPairedRowsFinite

/-! # Two noise scales for ordinary binary LWE samples -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedSecurity

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot index_negligible)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open NativeExtend (medium overhead hashCost hash_small hash_bound movementPoly)
open NativeResize (liftTest gates movement)
open Extrapolate (score)
open FormalProof4FHE.BlockBinary
open PairedRows (SingleBound circuitCost)
open PairedCompression (switchCost errorCost Covers allowance)
open NativeCoupled (samples length_eq common independent uniform)

/-! ## A second noise scale for the matrix experiments -/

section

variable (k : ℕ) {d m : ℕ}
local notation "Q" => ZMod (modulus k)
local notation "half" => (1 / 2 : ℝ)^k
local notation "slow" => (1 / 2 : ℝ)^(atRoot k)

def innerRadius (i : ℕ) := 2^(atRoot i)

def innerNoise (i : ℕ) := UniformInterval.sample (modulus i) (innerRadius i) (retries i)

theorem inner_bound (e : Q) (he : e ∈ support (innerNoise k)) :
    (LatticeCrypto.centeredRepr e).natAbs ≤ innerRadius k :=
  UniformInterval.sample_support_centered_bound _ _ _ _ he

theorem space (hk : 64 ≤ k) : innerRadius k * innerRadius k ≤ radius k := by
  have hs : 8 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have ht := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
  change 2^(atRoot k)*2^(atRoot k) ≤ 2^(k+1)
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold atRoot
  nlinarith

theorem interval_loss (m R c a : ℕ) (hr : c * innerRadius k ≤ R) :
    Reduction.loss m R (retries k) (a*c) ≤ (m : ℝ) * ((a : ℝ)*slow + (half + half)) := by
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine add_le_add ?_ ?_
  · rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity),
      Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have h : (c : ℝ)*2^(atRoot k) ≤ R := by exact_mod_cast hr
    linarith [Nat.cast_nonneg (α := ℝ) R]
  rw [← two_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (show k ≤ retries k by change k ≤ (k+1)^2; nlinarith)) (by norm_num)

theorem small_loss (L A : Polynomial ℕ) (R c : ℕ → ℕ)
    (hr : ∀ᶠ i in atTop, c i * innerRadius i ≤ R i) :
    negligible (fun i ↦ ENNReal.ofReal
      (Reduction.loss (L.eval i) (R i) (retries i) (A.eval i*c i))) := by
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_eventuallyLE ?_ (scaled L (negligible_ofReal_add
    (scaled A (index_negligible hh)) (negligible_ofReal_add hh hh)))
  filter_upwards [hr] with i hi
  exact ENNReal.ofReal_le_ofReal (interval_loss i _ _ _ _ hi)

end

/-! ## Expanding a narrow batch at the smaller noise radius -/

section

variable (k : ℕ) {d m : ℕ}
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "q" => modulus k
local notation "B" => narrowPrecision k
local notation "Q" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Raw" => BatchTranscript (ZMod (modulus k)) d m
local notation "Reader" => BatchTranscript (ZMod (modulus k)) d m → ProbComp Bool
local notation "Wire" => batch (modulus k) d m (width k)
local notation "Source" => batch (modulus k) d (count k) (width k)
local notation "col" => Recycle.Col (modulus k) d
local notation "vec" => Recycle.Vec (modulus k) d

noncomputable def expansion (L : Polynomial ℕ) :=
  Reduction.loss (L.eval k) (innerRadius k) (retries k) (movement N M 1 B)

theorem expansion_small (L : Polynomial ℕ) :
    negligible (fun i ↦ ENNReal.ofReal (expansion i L)) := by
  simpa only [expansion,NativeExtend.movement_eval,mul_one] using
    small_loss L movementPoly innerRadius (fun _ ↦ 1) (Eventually.of_forall (by simp))

theorem compile (hd : d ≤ N) (L P : Polynomial ℕ) (hm : m ≤ L.eval k) {F : Reader}
    (hf : Mixture Wire F (P.eval k)) :
    Mixture Source (liftTest 1 (innerNoise k) F) ((NativeExtend.overhead L P).eval k) := by
  have hx : Mixture (batch q d m (0+W)) F (P.eval k) := by rwa [zero_add]
  have h := NativeResize.mixture (r := M) (l := 0) rfl (show q = 2^W by unfold modulus; rfl)
    (one_mul q).symm (innerNoise k) hx
  rw [zero_add] at h
  obtain ⟨I,hI,p,f,hp,hs,hg,he⟩ := h
  refine ⟨I,hI,p,f,hp,hs,?_,he⟩
  intro i
  apply (hg i).budget
  rw [NativeExtend.overhead_eval]
  unfold gates
  gcongr

noncomputable def gap (F : Reader) (s : Ks) :=
  |score (Tangent.Twin.fixed (innerNoise k) m s) F - score ($ᵗ Raw) F|

noncomputable def originalGap (F : Reader) (s : Ks) :=
  |score (Tangent.Twin.fixed (narrow k) M s) (liftTest 1 (innerNoise k) F) -
    score ($ᵗ BatchTranscript Q d M) (liftTest 1 (innerNoise k) F)|

theorem expand (hd : d ≤ N) (L : Polynomial ℕ) (hm : m ≤ L.eval k) (F : Reader) (s : Ks) :
    gap k F s ≤ (expansion k L + hashCost k L) + (originalGap k F s + hashCost k L) := by
  have hr := NativeResize.real (r := M) (one_mul q).symm (innerRadius k) (retries k) F s
    (narrow k) B (narrow_support_bound k)
  have hu := NativeResize.uniform (n := d) (r := M) (one_mul q).symm (innerNoise k) F
  have ha : Fintype.card vec ≤ q^(N+1) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos q) (hd.trans (Nat.le_succ _))
  have hb : Fintype.card col ≤ q^(N+1) := by
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,ZMod.card,← pow_succ]
    exact Nat.pow_le_pow_right (NeZero.pos q) (Nat.succ_le_succ hd)
  have hx : Reduction.loss m (innerRadius k) (retries k) (movement d M 1 B) ≤ expansion k L := by
    unfold expansion Reduction.loss movement
    gcongr
  rw [abs_sub_comm] at hr
  exact (abs_sub_le _ _ _).trans (add_le_add (hr.trans (add_le_add hx (hash_bound k L hm ha)))
    ((abs_sub_le _ _ _).trans (add_le_add le_rfl (hu.trans (hash_bound k L hm hb)))))

end

/-! ## One ordinary binary LWE assumption for the two matrix comparisons -/

section

variable (k : ℕ) {d m : ℕ}
local notation "Raw" => BatchTranscript (ZMod (modulus k)) d m
local notation "Reader" => BatchTranscript (ZMod (modulus k)) d m → ProbComp Bool

theorem mean_bound (F : Reader) :
    LearningWithErrors.realAdvantage (binary d m (innerNoise k)) F ≤ 𝔼 s, gap k F s := by
  rw [advantage_eq_boolDistAdvantage,ProbComp.boolDistAdvantage]
  unfold LearningWithErrors.realExperiment LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d m (innerNoise k)) =
    ($ᵗ Raw) from AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  change |score (LearningWithErrors.distr (binary d m (innerNoise k))) F -
    score ($ᵗ Raw) F| ≤ _
  have h : score (LearningWithErrors.distr (binary d m (innerNoise k))) F =
      𝔼 s, score (Tangent.Twin.fixed (innerNoise k) m s) F := by
    unfold Extrapolate.score
    rw [probOutput_congr rfl (Tangent.Joint.fixed (innerNoise k) F),
      BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  rw [h]
  have he := Finset.abs_expect_le (s := Finset.univ) (fun s ↦
    score (Tangent.Twin.fixed (innerNoise k) m s) F - score ($ᵗ Raw) F)
  rw [Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty] at he
  exact he

theorem single (hl : Hard cubic) (L P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i m, m ≤ L.eval i →
        SingleBound (innerNoise i) (cubic i) m (width i) (P.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure cubic hl (NativeExtend.overhead L P) 1
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add (expansion_small L) (hash_small L))
    (negligible_ofReal_add he (hash_small L)),?_⟩
  intro i m hm F hf
  have hs := h i Unit (by simp) (fun _ ↦ ()) (fun _ ↦ liftTest 1 (innerNoise i) F)
    (fun _ ↦ compile i (fits i) L P hm hf)
  refine (mean_bound i F).trans ((Finset.expect_le_expect
    (s := Finset.univ) (fun s _ ↦ expand i (fits i) L hm F s)).trans ?_)
  simp only [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty]
  exact add_le_add le_rfl (add_le_add hs le_rfl)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedSecurity

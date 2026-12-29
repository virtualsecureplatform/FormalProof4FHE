import FormalProof4FHE.LWE.GSWOneCircularCoveredHintSecurity

/-! # Using polynomial noise in each coordinate of one linear observation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeTriangle (split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Paying for a polynomial error in every entry of the vector -/

section

variable (m : DimFamily) (k : ℕ) (L : Polynomial ℕ)
local notation "idx" => atRoot k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "ok" => atRoot k ≤ k

local notation "u" => 2^(width k - (scale k + atRoot k))
local notation "d" => m.len k
local notation "pairs" => Nat.choose (m.len k) 2
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))
local notation "step" => NativeResize.movement (m.len k) (Nat.choose (m.len k) 2)
  (2^(width k - (scale k + atRoot k))) ((m.len k+1) * Polynomial.eval k L)
local notation "err" => (m.len k + 1) * Polynomial.eval k L
local notation "N" => dimension k

noncomputable def cap : Polynomial ℕ := 1 + size^2*((size+1)*L) + size

noncomputable def fee := Reduction.loss (count k) rad retry step

theorem room : ∀ᶠ i in atTop, (m.len i+1) * L.eval i ≤ 2^(atRoot i) := by
  have ht := Mini.Remix.grows.eventually
    (eventually_polynomial_lt (NativeTable.rescale ((size+1)*L)))
  filter_upwards [ht] with i hi
  have hn := (NativeTable.rescale_bound i ((size+1)*L)).trans hi.le
  rw [Polynomial.eval_mul,Polynomial.eval_add,size_eq,Polynomial.eval_one] at hn
  exact le_trans (Nat.mul_le_mul_right _ (Nat.succ_le_succ (m.upper i))) hn

theorem cap_bound : step ≤ (cap L).eval k * u := by
  have hd : d ≤ N := m.upper k
  have ht : pairs ≤ N^2 := (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)
  rw [show step = (1+pairs*err+d)*u by unfold NativeResize.movement; ring]
  simp only [cap,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_mul,
    Polynomial.eval_one,size_eq]
  gcongr

theorem fee_le (hk : ok) :
    fee m k L ≤ (count k:ℝ) * ((((cap L).eval k:ℕ):ℝ) + 2) * (1/2:ℝ)^idx := by
  have hh : (step:ℝ) / (2*rad+1) ≤ (((cap L).eval k:ℕ):ℝ) * (1/2:ℝ)^idx := by
    rw [div_pow,one_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (Nat.mul_le_mul_right (2^idx) (cap_bound m k L)).trans
      (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (NativeTriangle.wide k hk))
  have ht := (retry_error_le_half_pow k).trans (pow_le_pow_of_le_one (by norm_num)
    (by norm_num) hk)
  unfold fee Reduction.loss
  rw [mul_assoc (count k:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

theorem fee_small : negligible (fun i ↦ ENNReal.ofReal (fee m i L)) := by
  have ht := scaled (rowPolynomial * (cap L+2))
    (index_negligible DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_eventuallyLE ?_ ht
  filter_upwards [smaller] with i hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_ofNat,
    rowPolynomial_eval,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat] using fee_le m i L hi

end

/-! ## A uniform estimate for the resulting scalar error -/

section

variable (m : DimFamily) (k : ℕ) (L : Polynomial ℕ)
local notation "idx" => atRoot k
local notation "a" => cutoff k
local notation "g" => native k
local notation "pub" => publicSamples k
local notation "rad" => wideRadius k
local notation "retry" => retries k
local notation "offer" => ViewObserver k
local notation "ok" => atRoot k ≤ k
local notation "Keys" => Bits (m.len k)
local notation "E" => NativeTriangle.split m k
local notation "reduce" => Restriction.reduce (NativeTriangle.split m k) (native k) (publicSamples k)
local notation "compiled" => NativeTriangle.observer m k

local notation "l" => HelperEntropy.padding k
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) (m.len k)) (Nat.choose (m.len k) 2)
local notation "Body" => Fin (Nat.choose (m.len k) 2) → ZMod (modulus (atRoot k))
local notation "loss" => Reduction.loss (errorCount (native k) (dimension k) (publicSamples k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "rho" => StoredParity.Circuit.Correction.Worst.loss k
local notation "rand" => SparseFlip.randomize k
local notation "reader" D:arg => BareTriangle.observer m k D
local notation "Outer" => Bits (dimension k - m.len k)
local notation "join" => Restriction.join (NativeTriangle.split m k) Bool
local notation "err" => (m.len k + 1) * Polynomial.eval k L

theorem at_key (hk : ok) (he : err ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ err) :
    |Pr[= true | compiled D (TableSeed.table m k A s f true)].toReal -
      TriangleBit.suffix m k D s| ≤ fee m k L + TableSeed.charge m k A := by
  have hs (j : Fin (native k).levels) :
      2^(j.val-a) * (l*err) ≤ 2^a :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he)).trans
      (AlternatingHint.scales_high k hk j)
  have h := TableSeed.point E g pub a (split_low k hk) (split_large k hk) (modulus_split k hk)
    (scale_power k hk) (pow_dvd_pow 2 (bits_fit k hk).1) rfl rad retry err hs
    (reduce D) A s f hf true
  rw [BareTriangle.true_law] at h
  simp only [TriangleBit.suffix,FirstSecret.genuine,SparseFlip.genuine,SparseFlip.atNoise]
  refine h.trans ?_
  rw [TableSeed.charge,← add_assoc,← add_assoc]
  exact add_le_add (add_le_add (le_add_of_nonneg_right (by unfold Reduction.loss; positivity))
    le_rfl) le_rfl

theorem point (hk : ok) (he : err ≤ 2^idx) (D : offer) (A : Mask) (s : Keys)
    (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ err) :
    |Pr[= true | (reader D) (TableSeed.table m k A s f true)].toReal -
      BareTriangle.realMean k D| ≤ (fee m k L + TableSeed.charge m k A) + rho := by
  refine (abs_sub_le _ _ _).trans (add_le_add (at_key m k L hk he (rand D) A s f hf) ?_)
  have ht := PlantedMasks.uniform_bound
    (f := fun y : Outer ↦ FirstSecret.genuine k (rand D) (join (s,y)))
    («g» := fun _ ↦ BareTriangle.realMean k D)
    (fun y ↦ SparseFlip.real_bound k D (join (s,y)))
  rw [Finset.expect_const Finset.univ_nonempty] at ht
  exact ht

end

end FormalProof4FHE.LWE.GSWOneCircular.VectorOnly

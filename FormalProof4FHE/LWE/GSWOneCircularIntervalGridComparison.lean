import FormalProof4FHE.LWE.GSWOneCircularIntervalLiftSecurity

/-! # The residual comparison for a parity table in the interval game -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalGrid
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open NativeBias (iid_average uniform_average)
open NativeShort (price project mat)
open HelperEntropy (exchange)
open Amplify (swapE pure_flag)
open NativeExtend (medium)
open NativeSpread (fixed uniform start risk branch output simulate shifted embed SmallCost)
open NativeResize (widen merge discrepancy)
open TFHE.NoiseBounds
open HelperEntropy (padding modulus_split high)
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open IntervalDepth (idx below keep budget budget_le split_modulus)
open IntervalCover (radiusAt)
open NativeLift (work cap cap_small mean_charge)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover (noise)
open IntervalDepth (observe law)
open NativeHints (body upperPart lower_bound penalty decomposition)
open ParityGrid (Place free encode turn model model_shift turn_symm)
open NativeCarry (shift)

/-! ## Space for parity tables of every fixed order -/

section

theorem space {d r D : ℕ} (he : (8*D*r)^2 ≤ d+1) : ParityGrid.Room d r D := by
  let m : ℝ := d+1
  have hm : 0 < m := by unfold m; positivity
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm)
  rw [Real.log_sqrt hm.le] at h
  have hs : (8:ℝ)*D*r ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le
    unfold m
    exact_mod_cast he
  unfold ParityGrid.Room
  change 4*(D:ℝ)*(r + Real.log (m^r)) ≤ m
  rw [Real.log_pow]
  calc
    _ ≤ 4*(D:ℝ)*(r * (2*Real.sqrt m)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) r)]
    _ = (8*D*r) * Real.sqrt m := by ring
    _ ≤ Real.sqrt m * Real.sqrt m := mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)
    _ = m := Real.mul_self_sqrt hm.le

def depth (r : ℕ) := 5*(4*r)

theorem room {r : ℕ} (hr : r ≠ 0) :
    ∀ᶠ i in atTop, ParityGrid.Room (free i r) r (dimension (idx (depth r + 1) i)) := by
  have hz : 5 * (4*r) < 2^(depth r+1) :=
    lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
  filter_upwards [IntervalDepth.few _ _ hz,
    (IntervalDepth.tends (depth r + 1)).eventually (eventually_ge_atTop (8*r))] with i hi hk
  let D := dimension (idx (depth r+1) i)
  have hd : 8*r ≤ D := hk.trans (by
    rw [show D = dimension (idx (depth r+1) i) from rfl,Correction.Worst.Padding.dim_formula]
    exact (Nat.le_succ _).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ (by decide))))
  apply space
  rw [ParityGrid.side i hr,Nat.le_nthRoot_iff hr]
  have hm : 8*D*r ≤ D^2 := by
    rw [mul_right_comm,sq]
    exact Nat.mul_le_mul_right _ hd
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left hm 2) r).trans ?_
  rw [← pow_mul,← pow_mul,← mul_assoc 2 2 r]
  refine (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left D (by decide : 0 < 2)) _).trans
    (hi.trans ?_)
  rw [Correction.Worst.Padding.dim_formula]
  exact (Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

end

/-! ## Removing low internal products in the interval-noise game -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "pub" => publicSamples k
local notation "T" => (Finset.univ : Finset (Fin (dimension k)))
local notation "χ" => IntervalCover.noise k
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "Noise" => ProbComp.sampleIID (count k) (IntervalCover.noise k)

noncomputable def trial (f : O) (s : Ks) (v : Y) (A : Mask) :=
  Pr[= true | Noise >>= fun e ↦ f (save (A,binaryEmbed s ᵥ* A + v + e))].toReal

theorem formula (f : O) (s : Ks) (v : Y) : adj f s v = 𝔼 A, trial k f s v A := by
  have h := IntervalDepth.translate k χ f s 0 v
  rw [neg_zero,vecMul_zero,zero_add,IntervalLift.query] at h
  rw [← h]
  simp only [Extrapolate.score,IntervalLift.translated,Tangent.Twin.fixed,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,PartialSearch.event,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,trial,
    expectation_pure,Prod.mk_add_mk,add_zero,add_right_comm _ v]

theorem radius_bound (hk : IntervalCover.Ready k) :
    Reduction.loss M (radiusAt k) (retries k) (GSWOneCircular.weight k) ≤ penalty k := by
  unfold penalty Reduction.loss
  have hr := IntervalCover.radius_ge hk
  gcongr

theorem erase (hk : IntervalCover.Ready k) (f : O) (s : Ks) :
    |adj f s (sig s) - adj f s (body k T s + upperPart k T s)| ≤ penalty k := by
  rw [decomposition k T s,formula,formula]
  refine le_trans ?_ (radius_bound k hk)
  apply PlantedMasks.uniform_bound
  intro A
  unfold trial
  rw [← add_assoc (binaryEmbed s ᵥ* A)]
  exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    (Affine.Lossy.flood _ _ _ _ _ (lower_bound k T s) (fun b ↦ f (save (A,b))))

theorem advantage_eq (f : O) :
    adv f = |𝔼 s, (adj f s (sig s) - adj f s 0)| := by
  change |score (GSWOneCircular.real (native k) N pub χ) f -
    score (GSWOneCircular.zero (native k) N pub χ) f| = _
  rw [IntervalDepth.real_law,IntervalDepth.zero_law,← Finset.expect_sub_distrib]
  simp only [IntervalDepth.real_signal]
  rfl

end

/-! ## Exact remaining comparison on the original stored array -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "T" => (Finset.univ : Finset (Fin (dimension k)))
local notation "adj" => IntervalDepth.observe k (IntervalCover.noise k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (IntervalCover.noise k)
local notation "sig" => StoredParity.signal (native k) (publicSamples k)

variable {a : ℕ} (ι : Place k a)

noncomputable def residual (f : O) (l s : Ks) :=
  adj f s (model k ι l s + shift k T (turn k ι l s)) - adj f s (model k ι l s)

noncomputable def gap (f : O) := |𝔼 l, 𝔼 x, residual k ι f l (encode ι l x)|

noncomputable def error (f : O) :=
  𝔼 l, 𝔼 x, |adj f (encode ι l x) (model k ι l (encode ι l x)) - adj f (encode ι l x) 0|

theorem point (hk : IntervalCover.Ready k) (f : O) (l s : Ks) :
    |adj f s (sig s) - adj f s 0 - residual k ι f l s| ≤
      penalty k + |adj f s (model k ι l s) - adj f s 0| := by
  rw [residual,model_shift,
    show ∀ a b c d : ℝ, a - b - (c - d) = a - c + (d - b) from fun _ _ _ _ ↦ by ring]
  exact (abs_add_le _ _).trans (add_le_add (erase k hk f s) le_rfl)

theorem bound (hk : IntervalCover.Ready k) (f : O) :
    |adv f - gap k ι f| ≤ penalty k + error k ι f := by
  rw [advantage_eq,gap,error,ParityGrid.uniform k ι]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (ι := Ks) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun l _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs =>
    lhs
    rw [← Finset.expect_const (ι := Bits (free k (a+2))) Finset.univ_nonempty (penalty k)]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun x _ ↦ point k ι hk f l (encode ι l x)

theorem invisible (f : O) (hf : ParityGrid.Reads k a f) (l s : Ks) (v : Y) :
    adj f s (v + shift k T (turn k ι l s)) = adj f s v := by
  rw [formula,formula]
  apply Finset.expect_congr rfl
  intro A _
  rw [trial,trial,PartialSearch.event,PartialSearch.event]
  apply congrArg (expectation _)
  funext e
  rw [← add_assoc,add_right_comm _ (shift k T (turn k ι l s))]
  simp only [ParityGrid.unchanged k ι f hf A _ l s]

theorem vanish (f : O) (hf : ParityGrid.Reads k a f) : gap k ι f = 0 := by
  simp [gap,residual,invisible k ι f hf]

end

end FormalProof4FHE.LWE.GSWOneCircular.IntervalGrid

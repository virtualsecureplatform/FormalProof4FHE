import FormalProof4FHE.LWE.GSWOneCircularNativeCubeRate

/-! # A sufficient cube criterion for full fresh GSW observers -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => HelperEntropy.Image k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
local notation "D" => dimension (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Tmat" => Fin N → HelperEntropy.Image k
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (dimension (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)
local notation "ScaleOK" => (atRoot k ≤ k)
local notation "Half" => (1/2:ℝ)^k

local notation "Observers" => Finset (Fin (dimension k)) → ViewObserver k
open NativeProtocol (atMessage orbit disclosed disclosed_le Efficient undo)
open Tangent.Clique (guessAt)

open NativeBias (dither dither_bound simulate shiftedView takeRows uniform_average
  iid_average pay payoff correlated independentMean mean_law mean_uniform)
open TFHE.NoiseBounds
local notation "mag" => LatticeCrypto.centeredRepr
local notation "large" => (narrowPrecision (atRoot k))

def lowBits (h : ℕ) (v : im) : im := fun j ↦ ((v j).val % 2^h : ℕ)

theorem representative (h : ℕ) : Representative h (lowBits k h) := by
  intro z
  refine ⟨fun i ↦ ((z i).val / 2^h : ℕ),?_⟩
  funext i
  simp only [Pi.add_apply,lowBits,Pi.smul_apply]
  rw [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

def Enough (h : ℕ) := 2^h + 1 ≤ large

theorem bit_cost (h : ℕ) (hh : Enough k h) (b : im) (i : Fin D) :
    (mag ((lowBits k h b - dither b) i)).natAbs ≤ large := by
  refine (centeredRepr_sub_natAbs_le _ _).trans (le_trans
    (Nat.add_le_add ?_ (dither_bound b i)) hh)
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity)).le

theorem small_shift (hk : ScaleOK) (h : ℕ) (hh : Enough k h) (x : Seeds) (b : im)
    (j : Fin M) : (mag (NativeBias.body (modulus_split k hk) x (lowBits k h b - dither b) j)).natAbs ≤
      displacement k := by
  have hd : D ≤ N := by simpa only [size_eq] using poly_mono size hk
  have hr : 0 < R := by have := NativeBias.available k; omega
  refine (high_bound (modulus_split k hk) _).trans ?_
  refine le_trans ?_ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_left _ ((Recycle.mix_bound _ _ (bit_cost k h hh b)
    (NativeBias.choices x) j).trans ((Nat.mul_le_mul_right _ hd).trans
      (Nat.le_mul_of_pos_left _ hr)))

theorem difference (hk : ScaleOK) (x : Seeds) (z b a : im) :
    NativeBias.body (modulus_split k hk) x (z + b) =
      NativeBias.body (modulus_split k hk) x (z + a) +
        NativeBias.body (modulus_split k hk) x (b - a) := by
  have hi (u v : im) : NativeBias.body (modulus_split k hk) x (u + v) =
      NativeBias.body (modulus_split k hk) x u + NativeBias.body (modulus_split k hk) x v := by
    funext j
    simp only [NativeBias.body,mix_add,Function.comp_apply,Pi.add_apply,map_add]
  rw [← hi]
  congr 1
  abel

theorem flood (hk : ScaleOK) (h : ℕ) (hh : Enough k h) (c : Low) (x : Seeds)
    (T : Tmat) (z b : im) (w : Obs) (d : offer) :
    |(expectation (freshLaw) fun e ↦
      Pr[= true | d (save (simulate k hk c x T e (z + lowBits k h b) + w))].toReal) -
      expectation (freshLaw) (fun e ↦
        Pr[= true | d (save (simulate k hk c x T e (z + dither b) + w))].toReal)| ≤
        HelperEntropy.charge k := by
  let A := HelperEntropy.join (modulus k) c (NativeBias.shortMask (takeRows k) x T)
  have hu := Affine.Lossy.flood (wideRadius k) (retries k) _
    (NativeBias.body (modulus_split k hk) x (z + dither b)) _
    (small_shift k hk h hh x b) (fun y ↦ d (save ((A,y) + w)))
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu
  simp only [simulate,NativeBias.lifted,difference k hk x z (lowBits k h b) (dither b)]
  simp only [PartialSearch.event] at he
  exact he

/-! ## Secret-indexed tests with a bounded dual Gowers norm -/

section

variable {r b a : ℕ}
local notation "Fits" => Room (dimension k) (r+1) (NativeAux.bits k) b k
local notation "Price" => HelperEntropy.charge k
open NativeBias (Transfer)

noncomputable def depend (h : ℕ) (hk : ScaleOK) (w : Obs) (d : Family) (s : Ks) :=
  𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    correlated (lowBits k h) (payoff k hk w d c x e) s

theorem lift_bound (h : ℕ) (hk : ScaleOK) (hh : Enough k h) (w : Obs) (d : Family) (s : Ks) :
    |depend k h hk w d s - Extrapolate.score (shiftedView k hk s w) (d s)| ≤ Price := by
  rw [NativeBias.dependent_formula k hk s w d]
  unfold depend
  refine uniform_average _ _ fun c ↦ iid_average _ _ _ fun x _ ↦ ?_
  simp only [correlated,exchange]
  exact uniform_average _ _ fun T ↦ uniform_average _ _ fun b ↦
    flood k hk h hh c x T (binarySubsetSum T s) b w (d s)

def Controlled (r b : ℕ) (d : Family) := ∀ X, Dual r (2^b) (pay k d X)

theorem compare_restricted {u : ℕ} {ι : Bits u → Bits N}
    (hι : PullsBack im ι) (h : Room u (r+1) (NativeAux.bits k) b k)
    (J : (Tmat) → im → Ks → ℝ) (hJ : ∀ T z, Dual r (2^b) (J T z ∘ ι)) :
    (𝔼 s, |correlated (lowBits k (r+1)) J (ι s) - independentMean J (ι s)|) ≤ Half := by
  apply le_of_pow_le_pow_left₀ (show (2:ℕ)^(r+1) ≠ 0 by positivity) (by positivity)
  have hm := NativeCube.absolute_comparison hι _ (representative k (r+1)) J hJ
  rw [image_card,Nat.cast_pow,Nat.cast_ofNat] at hm
  exact hm.trans (rate h)

theorem compare (h : Fits) (J : (Tmat) → im → Ks → ℝ) (hJ : ∀ T z, Dual r (2^b) (J T z)) :
    (𝔼 s, |correlated (lowBits k (r+1)) J s - independentMean J s|) ≤ Half :=
  compare_restricted k (pullsBack_id im _) h J hJ

theorem separation (hk : ScaleOK) (h : Fits) (d : Family) (hd : Controlled k r b d) (w : Obs) :
    (𝔼 s, |depend k (r+1) hk w d s - NativeBias.benchmark k hk w (d s)|) ≤ Half := by
  simp_rw [depend,NativeBias.independent_formula k hk _ w d]
  refine mean_uniform k _ _ fun c ↦ mean_law k _ _ _ fun x ↦ mean_law k _ _ _ fun e ↦ ?_
  exact compare k h _ (fun T z ↦ hd _)

theorem conditional_gap (hk : ScaleOK) (h : Fits) (hh : Enough k (r+1)) {ε : ℝ}
    (hu : Transfer k hk a ε) (d : Family) (hd : ∀ s, Mixture S (d s) a)
    (hD : Controlled k r b d) (t : Ks) :
    (𝔼 s, |observe k (d s) s t - NativeBias.benchmark k hk (stamp g pub t) (d s)|) ≤
      ε + Price + Half := by
  let w := stamp g pub t
  have hm := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ hu s w (d s) (hd s))
  have hl := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ lift_bound k _ hk hh w d s)
  refine le_trans ?_ (add_le_add (add_le_add hm hl) (separation k hk h d hD w))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [as_message,abs_sub_comm (depend k (r+1) hk w d s)]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)

end

/-! ## Security for the original fresh key under the cube criterion -/

section

variable {r b a : ℕ}
open NativeBias (Transfer)

theorem family_bound (hl : Hard dimension) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (r b : ℕ), Room (dimension i) (r+1) (NativeAux.bits i) b i →
        Enough i (r+1) → ∀ d : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (d s) (P.eval i)) →
        Controlled i r b d → ∀ t, NativeProtocol.gap i d t ≤ ε i := by
  obtain ⟨ε,he,h⟩ := NativeBias.transfer hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  have hn := negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible
  have ht := negligible_ofReal_add (negligible_ofReal_add he HelperEntropy.charge_small)
    DiscreteGaussianTail.half_pow_negligible
  refine ⟨_,negligible_ofReal_add ht (negligible_ofReal_add hn hδ),?_⟩
  filter_upwards [h,hu,smaller,NativeBias.capacity] with i hi ha hk hc
  intro r b hr hb d hd hf t
  have hz := Finset.expect_le Finset.univ_nonempty fun s _ ↦
    NativeBias.fixed_gap i hk hc (hi hk) (d s) (hd s) t (ha _ (hd s) t)
  refine le_trans ?_ (add_le_add (conditional_gap i hk hr hb (hi hk) d hd hf t) hz)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

def Covered (E : Observers) := ∃ r b, Room N (r+1) (NativeAux.bits k) b k ∧
  Enough k (r+1) ∧ ∀ X, Dual r (2^b) (NativeBias.orbitBits k E X)

theorem pull (E : Observers) (h : ∀ X, Dual r (2^b) (NativeBias.orbitBits k E X)) (t : Ks) :
    Controlled k r b (atMessage k E t) := by
  intro X
  have he : pay k (atMessage k E t) X =
      fun s ↦ NativeBias.orbitBits k E X (Parity.combine t s) := by
    funext s
    rw [pay,atMessage,NativeProtocol.guess_swap]
    rfl
  rw [he]
  exact dual_translate (h X) t

theorem disclosure_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (E : ∀ i, Finset (Fin (dimension i)) → ViewObserver i)
    (he : ∀ i, Efficient i (E i) (P.eval i)) (h : ∀ᶠ i in atTop, Covered i (E i)) :
    negligible (fun i ↦ ENNReal.ofReal (disclosed i (E i))) := by
  obtain ⟨δ,hδ,hu⟩ := family_bound hl P
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativeFlip.retry_small hδ)
  filter_upwards [hu,h] with i hi ha
  obtain ⟨r,b,hr,hb,hf⟩ := ha
  apply ENNReal.ofReal_le_ofReal
  exact (disclosed_le i _).trans (add_le_add le_rfl (Finset.expect_le Finset.univ_nonempty
    fun t _ ↦ hi _ _ hr hb (atMessage i _ t) (fun _ ↦ he i _) (NativeCube.pull i _ hf t) t))

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (d : ∀ i, ViewObserver i) (hd : Small d P)
    (h : ∀ᶠ i in atTop, Covered i (undo i (d i))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (d i))) := by
  have he := disclosure_secure hl (NativeFlip.cost P) (fun i ↦ undo i (d i))
    (fun i T ↦ NativeFlip.public_gates i P _ (hd i) T) h
  simp_rw [NativeProtocol.undo_gap] at he
  exact negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i (d i)))
    (negligible_ofReal_add he (NativeFlip.zero_to_ideal hl P d hd))

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube

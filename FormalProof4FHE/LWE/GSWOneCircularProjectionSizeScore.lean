import FormalProof4FHE.LWE.GSWOneCircularProjectionSizeTransfer

/-! # Comparing a projected word with an independent one -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize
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
open Mini.Remix (square_bound index_negligible poly_mono)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open LeftoverHash (binarySubsetSum)
open Extrapolate (score)
open NativeBias (takeRows lifted coins dither pay uniform_average iid_average mean_uniform mean_law
  correlated independentMean)
open TFHE.NoiseBounds

/-! ## Absorbing low projected digits at the original fresh error radius -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Obs" => HelperEntropy.Observation k
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "idx" => atRoot k
local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

local notation "scaleOK" => atRoot k ≤ k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

local notation "mag" => LatticeCrypto.centeredRepr

def low (h : ℕ) (z : im) : im := fun i ↦ ((z i).val % 2^h : ℕ)

theorem representative (h : ℕ) : NativeCube.Representative h (low k d h) := by
  intro z
  refine ⟨fun i ↦ ((z i).val / 2^h : ℕ),?_⟩
  funext i
  simp only [Pi.add_apply,low,Pi.smul_apply]
  rw [nsmul_eq_mul,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

/-- The noise bound has room for the sample count as well as the precision. -/
def Enough (h : ℕ) := 2^h + 1 ≤ R * narrowPrecision idx

theorem small (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h) (x : Seeds) (b : im)
    (j : Fin M) : (mag (NativeBias.body (modulus_split k hk) x (low k d h b - dither b) j)).natAbs ≤
      displacement k := by
  have hd : D ≤ N := hs.trans (by simpa only [size_eq] using poly_mono size hk)
  have ht (i : Fin D) : (mag ((low k d h b - dither b) i)).natAbs ≤ R * narrowPrecision idx := by
    refine (centeredRepr_sub_natAbs_le _ _).trans (le_trans
      (Nat.add_le_add ?_ (NativeBias.dither_bound b i)) hh)
    exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity)).le
  refine (high_bound (modulus_split k hk) _).trans ?_
  refine le_trans ?_ (Nat.le_add_left _ _)
  refine Nat.mul_le_mul_left _ ((Recycle.mix_bound _ _ ht (NativeBias.choices x) j).trans ?_)
  exact (Nat.mul_le_mul_right _ hd).trans_eq (by ring)

theorem difference (hk : scaleOK) (x : Seeds) (z b a : im) :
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

theorem flood (hs : hdim) (hk : scaleOK) (h : ℕ) (hh : Enough k h) (c : Low) (x : Seeds)
    (T : Tmat) (z b : im) (w : Obs) (F : offer) :
    |(expectation (freshLaw) fun e ↦
      Pr[= true | F (save (simulate k d hk c x T e (z + low k d h b) + w))].toReal) -
      expectation (freshLaw) (fun e ↦
        Pr[= true | F (save (simulate k d hk c x T e (z + dither b) + w))].toReal)| ≤
        HelperEntropy.charge k := by
  let A := HelperEntropy.join (modulus k) c (NativeBias.shortMask (takeRows k) x T)
  have hu := Affine.Lossy.flood (wideRadius k) (retries k) _
    (NativeBias.body (modulus_split k hk) x (z + dither b)) _
    (small k d hk hs h hh x b) (fun y ↦ F (save ((A,y) + w)))
  have he := (abs_probOutput_toReal_sub_le_tvDist _ _).trans hu
  simp only [simulate,NativeBias.lifted,difference k d hk x z (low k d h b) (dither b)]
  simp only [PartialSearch.event] at he
  exact he

end

/-! ## A smaller projection in the experiment with binary orientations -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "im" => Fin (d (atRoot k)) → ZMod (modulus (atRoot k))
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

local notation "D" => d (atRoot k)
local notation "R" => (count (atRoot k)+count (atRoot k))
local notation "V" => ZMod (modulus (atRoot k))
local notation "Q" => ZMod (modulus k)
local notation "Tmat" => Fin N → (Fin (d (atRoot k)) → ZMod (modulus (atRoot k)))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (padding k))
local notation "Seeds" => Fin M → Bits D × (Fin R → V) × (Fin R → V)

local notation "Family" => Bits (dimension k) → ViewObserver k
local notation "coinLaw" => ProbComp.sampleIID (count k) (NativeBias.coins
  (d (atRoot k)) (count (atRoot k)+count (atRoot k)) (narrow (atRoot k)))
local notation "freshLaw" => ProbComp.sampleIID (count k) (fresh k)

local notation "scaleOK" => atRoot k ≤ k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

noncomputable def payoff (hk : scaleOK) (F : Family) (c : Low)
    (x : Seeds) (e : Fin M → Q) (T : Tmat) (z : im) :=
  pay k F (simulate k d hk c x T e z)

noncomputable def marked (hk : scaleOK) (h : ℕ) (F : Family) (s : Ks) :=
  𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    correlated (low k d h) (payoff k d hk F c x e) s

noncomputable def reference (hk : scaleOK) (f : offer) :=
  𝔼 c, expectation (coinLaw) fun x ↦ expectation (freshLaw) fun e ↦
    𝔼 T, 𝔼 z, Pr[= true | f (save (simulate k d hk c x T e z))].toReal

/-- After fixing the simulation coins, compare the projected subset sum
with an independent group element. -/
def Accurate (hk : scaleOK) (h : ℕ) (F : Family) (α : ℝ) :=
  ∀ c x e, let J := payoff k d hk F c x e
           (𝔼 s, |correlated (low k d h) J s - independentMean J s|) ≤ α

theorem marked_le (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h)
    (F : Family) (s : Ks) :
    |marked k d hk h F s - score (shiftedView k d hk s 0) (F s)| ≤ HelperEntropy.charge k := by
  simp only [marked,score_shifted,add_zero]
  refine uniform_average _ _ fun c ↦ iid_average _ _ _ fun x _ ↦ ?_
  simp only [correlated,exchange,payoff,pay]
  refine uniform_average _ _ fun T ↦ uniform_average _ _ fun b ↦ ?_
  simpa only [add_zero] using flood k d hs hk h hh c x T (binarySubsetSum T s) b 0 (F s)

theorem Accurate.bound {hk : scaleOK} {h : ℕ} {F : Family} {α : ℝ}
    (hF : Accurate k d hk h F α) :
    (𝔼 s, |marked k d hk h F s - reference k d hk (F s)|) ≤ α := by
  exact mean_uniform k _ _ fun c ↦ mean_law k _ _ _ fun x ↦ mean_law k _ _ _ fun e ↦ hF c x e

theorem actual (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h)
    {a : ℕ} {ε α : ℝ} (ht : Transfer k d hk a ε)
    (F : Family) (hf : ∀ s, Mixture S (F s) a) (hF : Accurate k d hk h F α) :
    (𝔼 s, |observe k (F s) s (blank k) - reference k d hk (F s)|) ≤
      ε + HelperEntropy.charge k + α := by
  have hm := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ ht s 0 (F s) (hf s))
  have hl := Finset.expect_le Finset.univ_nonempty (fun s _ ↦ marked_le k d hk hs h hh F s)
  refine le_trans ?_ (add_le_add (add_le_add hm hl) (hF.bound k d))
  rw [← Finset.expect_add_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [NativeWindow.observe_zero,abs_sub_comm (marked k d hk h F s)]
  exact (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le _ _ _) le_rfl)

end

/-! ## Transferring an absolute estimate for a projection to the ordinary key -/

section

variable (k : ℕ) (d : ℕ → ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k

local notation "scaleOK" => atRoot k ≤ k
local notation "hdim" => d (atRoot k) ≤ dimension (atRoot k)

local notation "uniformView" => GSWOneCircular.ideal (native k) N pub

theorem fixed_reference (hk : scaleOK) (hs : hdim) (h : ℕ) (hh : Enough k h)
    {a : ℕ} {ε δ α : ℝ} (ht : Transfer k d hk a ε)
    (f : offer) (hf : Mixture S f a) (hF : Accurate k d hk h (fun _ ↦ f) α)
    (hu : (𝔼 s, |observe k f s (blank k) - score uniformView f|) ≤ δ) :
    |reference k d hk f - score uniformView f| ≤ ε + HelperEntropy.charge k + α + δ := by
  have hb := actual k d hk hs h hh ht _ (fun _ ↦ hf) hF
  refine le_trans ?_ (add_le_add hb hu)
  rw [← Finset.expect_add_distrib,← Finset.expect_const (s := Finset.univ (α := Ks))
    Finset.univ_nonempty |reference k d hk f - score uniformView f|]
  apply Finset.expect_le_expect
  intro s _
  rw [abs_sub_comm (observe k f s (blank k))]
  exact abs_sub_le _ _ _

theorem bounded (hd : ∀ i, d i ≤ dimension i) (hl : Hard d) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (h : ℕ), Enough i h → ∀ F : Bits (dimension i) → ViewObserver i,
        (∀ s, Mixture (StoredParity.Circuit.wires i) (F s) (P.eval i)) →
        (∀ hi, Accurate i d hi h F ((1/2:ℝ)^i)) →
        (∀ hi s, Accurate i d hi h (fun _ ↦ F s) ((1/2:ℝ)^i)) →
        NativeProtocol.gap i F (blank i) ≤ ε i := by
  obtain ⟨ε,he,ht⟩ := transfer d hd hl P
  obtain ⟨δ,hδ,hu⟩ := NativeSpan.uniform_labels
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hd hl) P
  have hn := negligible_ofReal_add (negligible_ofReal_add he HelperEntropy.charge_small)
    DiscreteGaussianTail.half_pow_negligible
  refine ⟨_,negligible_ofReal_add hn (negligible_ofReal_add hn hδ),?_⟩
  filter_upwards [ht,hu,smaller] with i hi ha hk
  intro h hh F hf hF hc
  have hb := Finset.expect_le Finset.univ_nonempty fun s _ ↦ fixed_reference i d hk (hd _) h hh
    (hi hk) (F s) (hf s) (hc hk s) (ha _ (hf s) (blank i))
  refine le_trans ?_ (add_le_add (actual i d hk (hd _) h hh (hi hk) F hf (hF hk)) hb)
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun _ _ ↦ abs_sub_le _ _ _

end

end FormalProof4FHE.LWE.GSWOneCircular.ProjectionSize

import FormalProof4FHE.LWE.GSWOneCircularSecretCubeRelease

/-! # A sufficient condition on a fraction of row orders -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SecretCube
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open NativeParity (accept offset)
open NativePublic (run)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

/-! ## A bound when a fraction of orders preserve half the conditional gap -/

section

variable (k : ℕ) {u l : ℕ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "mark" => stamp (native k) (publicSamples k)
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "gapOf" => advantage (native k) N (publicSamples k) (fresh k)
local notation "S" => StoredParity.Circuit.wires k
local notation "Tickets" => Bits u

open NativeParity (Control conditional advantage_le control_of_offset)
open NativeAux (mix combined combine)
open NativeHints (observeBody translated)

variable {r b : ℕ} {δ : ℝ}

open RowSwap (active two_stages mix_same mix_zero)

variable (L : Fin u × Fin l × Bool ↪ Fin (dimension k))
noncomputable def mass (s : Ks) (D : offer) (x : Tickets) : ℝ :=
  if localGap k L s D (fun _ ↦ false) ≤ 2 * localGap k L s D x then 1 else 0

def Persists (b : ℕ) (D : offer) :=
  ∀ s, 1 ≤ (b:ℝ) * (𝔼 x, mass k L s D x)

theorem local_zero (s : Ks) (D : offer) :
    localGap k L s D (fun _ ↦ false) =
      |run (fresh k) s (mark s) (rawTest D) - run (fresh k) s 0 (rawTest D)| := by
  have h : study k L (fun _ ↦ false) D = (rawTest D) := by
    funext X
    rw [study,act_zero]
  rw [localGap,h]

theorem robust (s : Ks) (D : offer) (h : Persists k L b D) :
    localGap k L s D (fun _ ↦ false) ≤ (b:ℝ) * (𝔼 x, localGap k L s D x) * 2 := by
  let f := localGap k L s D
  let a := f (fun _ ↦ false)
  have hn (x) : 0 ≤ f x := abs_nonneg _
  have hh (x : Tickets) : mass k L s D x * a ≤ f x * 2 := by
    unfold mass
    split
    next hx =>
      rw [one_mul,mul_comm]
      exact hx
    rw [zero_mul]
    exact mul_nonneg (hn x) (by norm_num)
  have he := Finset.expect_le_expect (s := Finset.univ) (fun x _ ↦ hh x)
  rw [← Finset.expect_mul,← Finset.expect_mul] at he
  have hu := mul_le_mul_of_nonneg_right (h s) (hn (fun _ ↦ false))
  rw [one_mul,mul_assoc] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))

theorem bound (P : Polynomial ℕ) (hp : RowSwap.Price k u ((queryPoly P).eval k) 1 δ)
    (hδ : 0 ≤ δ) (D : offer) (hd : Mixture S D (P.eval k)) (h : Persists k L b D) :
    gapOf D ≤ b * (δ + δ + u * (1/2:ℝ)^l) * 2 := by
  have he := Finset.expect_le_expect (s := Finset.univ) (fun s _ ↦ robust k L s D h)
  simp only [local_zero,← Finset.expect_mul,← Finset.mul_expect] at he
  refine (NativeParity.advantage_le k D).trans (he.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (finite k L P hp hδ (fun _ ↦ D) (fun _ ↦ hd)) (Nat.cast_nonneg _)) (by norm_num)

theorem persists (D : offer) (h : ∀ X Y, release k L X = release k L Y →
    accept (rawTest D) X = accept (rawTest D) Y) : Persists k L 1 D := by
  have he (x : Tickets) (X : Obs) : Pr[= true | study k L x D X].toReal =
      Pr[= true | (rawTest D) X].toReal := h _ _ (release_act k L X x)
  have hs (s : Ks) (x : Tickets) : localGap k L s D (fun _ ↦ false) = localGap k L s D x := by
    simp only [localGap,run,score,PartialSearch.event,he]
  intro s
  have hm (x : Tickets) : mass k L s D x = 1 := by
    rw [mass,ite_eq_left]
    rw [hs s x,two_mul]
    exact le_add_of_nonneg_right (abs_nonneg _)
  simp [hm]

end

/-! ## One unresolved bit for each bit of the binary LWE secret -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

local notation "Board" i:arg d:arg =>
  Fin (d (atRoot i)) × Fin i × Bool ↪ Fin (dimension i)

theorem available (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) :
    ∀ᶠ i in atTop, Nonempty (Board i d) := by
  filter_upwards [smaller,eventually_ge_atTop 162] with i hs hi
  have hq := PrecisionGates.at_root i (by omega)
  have hx : d (atRoot i) ≤ 162*(i+1)^3 := by
    refine (hd _).trans ?_
    rw [dim_formula]
    calc
      _ = 2*((atRoot i+1)^2)^2*(atRoot i+1) := by ring
      _ ≤ 2*(9*(i+1))^2*(i+1) := by gcongr
      _ = _ := by ring
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,dim_formula]
  calc
    _ ≤ ((i+1)*(i+1)^3)*((i+1)*2) := by
      gcongr
      exact hx.trans (Nat.mul_le_mul_right _ (by omega))
      exact Nat.le_succ _
    _ = _ := by ring

theorem original (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : Board i d, Persists i L (J.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,h⟩ := RowSwap.price d hd hl (queryPoly P) 1
  have ht : negligible (fun i ↦ ENNReal.ofReal ((d (atRoot i):ℝ) * (1/2:ℝ)^i)) := by
    refine negligible_of_eventuallyLE ?_ (scaled size DiscreteGaussianTail.half_pow_negligible)
    filter_upwards [smaller] with i hi
    apply ENNReal.ofReal_le_ofReal
    rw [size_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (hd _).trans (by rw [dim_formula,dim_formula]; gcongr)
  have hw := scaled J (negligible_ofReal_add (negligible_ofReal_add hε hε) ht)
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hw hw)
  filter_upwards [h,hc] with i hi hh
  obtain ⟨L,hL⟩ := hh
  rw [Polynomial.eval_one] at hi
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_two] using bound i L P hi.2 hi.1 (D i) (he i) hL

theorem projected (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (he : Small D P)
    (hc : ∀ᶠ i in atTop, ∃ L : Board i d,
      ∀ X Y, release i L X = release i L Y →
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) X =
        accept (liftObserver (native i) (dimension i) (publicSamples i) (D i)) Y) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply original d hd hl P 1 D he
  filter_upwards [hc] with i hi
  obtain ⟨L,hL⟩ := hi
  rw [Polynomial.eval_one]
  exact ⟨L,persists i L _ hL⟩

theorem at_most_nine (k : ℕ) (hk : 625 ≤ k) : PrecisionGates.twoWidths (atRoot k) ≤ 9*k := by
  have hs : 25 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  have hq := Nat.le_sqrt.mp (le_refl (Nat.sqrt k))
  unfold PrecisionGates.twoWidths atRoot
  nlinarith [Nat.mul_le_mul_right (Nat.sqrt k) hs]

end

end FormalProof4FHE.LWE.GSWOneCircular.SecretCube

import FormalProof4FHE.LWE.GSWOneCircularCommonPhaseAffine

/-! # Weighted mask tests indexed by different blocks -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.CommonPhase
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open NativeHints (response body upperPart record observeBody)
open NativeFixedBody (uniform)
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock levelRow)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open LabelledBlock (gap)
open PairCertificates (Fractional tail)
open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshCertificates (same detail)
open RareShift (diff)

open NativeHints (address internal)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product at_level product)
open NativeSketch (charge residual)
open LabelledBlock (phase translate)

/-! ## Comparing a signed term through a small list of centered mask tests -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "χ" => fresh k

local notation "Pos" => Fin (dimension k)

local notation "base" => cutoff k

local notation "row" => publicColumn (native k) (n := N) (p := pub)

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

variable (D : ViewObserver k)

local notation "Label" T:arg => NativeHints.Label k T
local notation "Terms" => Bits N → PlantedMasks.Mask k → ℝ

/-- With one base response and the exterior secret fixed,
the test on masks can come from any list with at most m entries.
A separate coefficient is allowed at each key. -/
def Term (r m : ℕ) (B : ℝ) (U : Terms) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ (a : Ks → L) (g : Label T → L → O) (x : Label T → L → Y) (w : Ks → ℝ),
      (∀ l y, Mixture wire (g l y) r) ∧
      ∀ s, |w s| ≤ B ∧ U s = w s • centered k (g (record k T s) (a s)) (x (record k T s) (a s))

theorem nonnegative {r m : ℕ} {B : ℝ} {U : Terms} (h : Term k T r m B U) : 0 ≤ B := by
  obtain ⟨_,_,_,_,_,_,_,_,hu⟩ := h
  exact (abs_nonneg _).trans (hu (fun _ ↦ false)).1

theorem term (P : Polynomial ℕ) {d m : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ) (hd : d ≤ T.card)
    (p : Pos) (b : Y) {U : Terms} (hu : Term k T (P.eval k) m B U) :
    (𝔼 s, |measure k p s (b+upperPart k T s) (U s)|) ≤ B * δ := by
  have hB := nonnegative k T hu
  obtain ⟨L,hL,hm,a,g,x,w,hg,hw⟩ := hu
  let V := fun (l : NativeHints.Label k T) (y : L) ↦
    NativeResize.query k (NativeFixedBody.test k p b (x l y) (g l y)) (-rows k T l,0)
  let G (s : Ks) := V (record k T s) (a s)
  have hv (s : Ks) : Mixture (HelperEntropy.signals k) (G s) (Fee P) :=
    NativeResize.query_gate k _ _ (NativeFixedBody.gates k P _ (hg _ _) p b _) _
  have hh (s : Ks) : NativeBlock.Few k G T s m := by
    refine ⟨Finset.univ.image (fun y ↦ NativeBlock.row k (V (record k T s) y)),?_,?_⟩
    · exact Finset.card_image_le.trans (by simpa using hm)
    intro t ht
    have he : record k T t = record k T s := by
      funext i
      exact ht i.val (Finset.mem_compl.mp i.property)
    exact Finset.mem_image.mpr ⟨a t,Finset.mem_univ _,by simp only [G,he]⟩
  have hb := NativeBlock.priced k χ hp hδ G hv (fun _ ↦ T) (fun _ _ _ ↦ rfl) hh
  have hz : NativeBlock.shortfall k d T = 0 := ite_eq_right (not_lt.mpr hd)
  simp only [hz,Finset.expect_const Finset.univ_nonempty,add_zero] at hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hB)
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [(hw s).2,factor,affine,abs_mul]
  refine (mul_le_mul_of_nonneg_right (hw s).1 (abs_nonneg _)).trans ?_
  rw [← add_zero (binaryEmbed s ᵥ* rows k T (record k T s))]
  simp only [NativeBlock.loss,G,V,NativeResize.query_fresh,NativeResize.query_fair,
    NativeHints.translate_body,NativeFixedBody.ideal_eq,NativeSketch.residual,
    NativeFixedBody.fixed,le_refl]

end

/-! ## Summing over independently chosen blocks at the same truncated phase -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => fresh k

local notation "Pos" => Fin (dimension k)

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

local notation "C" => phase k Finset.univ
variable (D : ViewObserver k)

local notation "Family" => Bits N → Y → Mask → ℝ

def Signed (d r m : ℕ) (B : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (H : I → SetK) (w : I → Y → ℝ) (U : I → Family),
    (∀ i, d ≤ (H i).card) ∧
    (∀ i b, Term k (H i) r m (w i b) (fun s ↦ U i s (b + upperPart k (H i) s))) ∧
    (𝔼 b, ∑ i, w i b) ≤ B ∧
    ∀ s y, centered k D y = ∑ i, U i s y

theorem change (p : Pos) (U : Family) :
    (𝔼 y, 𝔼 s, |measure k p s y (U s y)|) =
      𝔼 b, 𝔼 s, |measure k p s (b+upperPart k T s) (U s (b+upperPart k T s))| := by
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  exact (Fintype.expect_equiv (Equiv.addRight (upperPart k T s)) _ _ (fun _ ↦ rfl)).symm

theorem component (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ) (hd : d ≤ T.card)
    (p : Pos) (w : Y → ℝ) (U : Family)
    (hu : ∀ b, Term k T (P.eval k) m (w b) (fun s ↦ U s (b + upperPart k T s))) :
    (𝔼 y, 𝔼 s, |measure k p s y (U s y)|) ≤ (𝔼 b, w b) * δ := by
  rw [change k T,Finset.expect_mul]
  exact Finset.expect_le_expect fun b _ ↦ term k T P hp hδ hd p b (hu b)

theorem pivot (P : Polynomial ℕ) {d m : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ)
    (h : Signed k D d (P.eval k) m B) (p : Pos) :
    (𝔼 b, 𝔼 s, charge k p D C (fun _ ↦ Equiv.refl _) b s) ≤ B*δ := by
  obtain ⟨I,hI,H,w,U,hd,hu,hb,hs⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hδ)
  rw [Finset.expect_sum_comm,Finset.sum_mul]
  refine le_trans ?_ (Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ component k (H i) P hp hδ (hd i) p (w i) (U i) (hu i))
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun y _ ↦ ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← measured,hs s,sum]
  exact Finset.abs_sum_le_sum_abs _ _

theorem total_bound (P : Polynomial ℕ) {d m : ℕ} {δ B : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ)
    (h : Signed k D d (P.eval k) m B) : total k D C ≤ N * (B*δ) := by
  refine (NativeSketch.collect k D C (fun _ ↦ Equiv.refl _)).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun p _ ↦ pivot k D P hp hδ h p)

end

end FormalProof4FHE.LWE.GSWOneCircular.CommonPhase

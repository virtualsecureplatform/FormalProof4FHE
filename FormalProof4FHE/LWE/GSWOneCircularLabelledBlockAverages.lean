import FormalProof4FHE.LWE.GSWOneCircularLabelledBlockRows

/-! # Uniform comparison with a response summary retained in both games -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.LabelledBlock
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
open NativeSketch (centered total deviation)
open NativeTag (OnMasks Local)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (gadgetBlock)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## Averaging an offset applied only to the second copy of the responses -/

section

open FreshBlockMean (shift coeff)

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "realKey" => GSWOneCircular.real (native k) N pub χ
local notation "zeroKey" => GSWOneCircular.zero (native k) N pub χ

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

noncomputable def gap (v : Y) := score realKey (F v) - score zeroKey (F v)

noncomputable def pool (v : Y) : O := Color.mix fun u : Table ↦ F (v + shift k T u)

theorem pooled (v : Y) : adv (pool k F T v) = |RareShift.step (shift k T) (gap k F) v| := by
  change |score realKey _ - score zeroKey _| = _
  simp only [pool,Tangent.Clique.Direct.Square.mix_score,← Finset.expect_sub_distrib]
  rfl

theorem gates {p : ℕ} (h : ∀ u, Mixture wire (F u) p) (v : Y) :
    Mixture wire (pool k F T v) p :=
  IntervalCover.Circuit.Gates.Decode.random ($ᵗ Table) _ fun _ ↦ h _

theorem at_mask (v b : Y) (A : Mask) :
    response k (pool k F T v) A b = 𝔼 u, response k (F (v + shift k T u)) A b := by
  unfold response pool Color.mix
  rw [probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]

theorem center (v b : Y) :
    centered k (pool k F T v) b = 𝔼 u, centered k (F (v + shift k T u)) b := by
  funext A
  simp only [Finset.expect_apply,centered,NativeFixedBody.uniform,at_mask,Finset.expect_sub_distrib]
  rw [Finset.expect_comm (f := fun C u ↦ response k (F (v + shift k T u)) C b)]

def Short (m : ℕ) :=
  ∀ b : Y, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ a : Ks → L, ∀ s t, record k T s = record k T t → a s = a t → ∀ v,
      centered k (F v) (b+upperPart k T s) =
        centered k (F (v+(upperPart k T s-upperPart k T t))) (b+upperPart k T t)

theorem few {m : ℕ} (h : Short k F T m) (v : Y) : Few k T m (pool k F T v) := by
  intro b
  obtain ⟨L,hL,hc,a,ha⟩ := h b
  refine ⟨L,hL,hc,a,?_⟩
  intro s t hs ht
  rw [center,center]
  refine Fintype.expect_equiv (Equiv.addRight (coeff k s - coeff k t)) _ _ fun u ↦ ?_
  rw [ha s t hs ht,Equiv.coe_addRight,FreshBlockMean.add,← add_assoc]
  have he : shift k T (coeff k s - coeff k t) = upperPart k T s - upperPart k T t := by
    apply eq_sub_iff_add_eq.mpr
    rw [FreshBlockMean.upper,← FreshBlockMean.add,sub_add_cancel,FreshBlockMean.upper]
  rw [he]

/-- Once the mask and the freely exposed words are fixed, the first
response may supply a label and the second response is shifted by v. -/
def Summary (m : ℕ) :=
  ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ K : Y → L, ∀ x y, FreshCertificates.same k x y → K x = K y →
      ∀ v w, x + v = y + w → ∀ A, response k (F v) A x = response k (F w) A y

theorem aligned (b : Y) (s t : Ks) :
    FreshCertificates.same k (b+upperPart k T s) (b+upperPart k T t) := by
  rw [FreshCertificates.same,NativeHints.expose_add,NativeHints.expose_add,
    FreshBlockMean.upper,FreshBlockMean.upper,FreshCertificates.hidden,FreshCertificates.hidden]

theorem short {m : ℕ} (h : Summary k F m) : Short k F T m := by
  obtain ⟨L,hL,hc,K,h⟩ := h
  intro b
  refine ⟨L,hL,hc,fun s ↦ K (b+upperPart k T s),?_⟩
  intro s t _ hx v
  have he := h _ _ (aligned k T b s t) hx v (v+(upperPart k T s-upperPart k T t)) (by abel)
  funext A
  simp only [centered,NativeFixedBody.uniform,he]

end

/-! ## Uniformly small averages while keeping the first response summary -/

section

open FreshBlockMean (shift coeff)

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

variable (F : Correction.Affine.Body k → ViewObserver k) (T : Finset (Fin (dimension k)))

def Bounded (a : ℕ) (ε : ℝ) :=
  ∀ H : SetK, a ≤ H.card → ∀ v, |RareShift.step (shift k H) (gap k F) v| ≤ ε

theorem mixture {a : ℕ} {ε : ℝ} (he : Bounded k F a ε)
    (ha : a ≤ T.card) (v : Y) :
    |RareShift.step (FreshBlockMean.move k (BlockChance.block T)) (gap k F) v| ≤ ε := by
  unfold RareShift.step FreshBlockMean.move
  rw [← Finset.univ_product_univ,Finset.expect_product]
  exact (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty
    fun i _ ↦ he _ (ha.trans (BlockChance.card T i).ge) v)

end

section

local notation "Prog" k:arg => Correction.Affine.Body k → ViewObserver k
local notation "ColSet" k:arg => Finset (Fin (dimension k))

def Family (k a m : ℕ) (F : Prog k) :=
  ∀ T : ColSet k, a ≤ T.card → Short k F T m

theorem uniform_bound (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, ∀ F : Prog i, (∀ v, Mixture (StoredParity.Circuit.wires i) (F v) (P.eval i)) →
      Family i (d (atRoot i)) (J.eval i) F → Bounded i F (d (atRoot i)) (ε i) := by
  obtain ⟨ε,he,ht⟩ := bounds d hd hl P J
  refine ⟨ε,he,?_⟩
  filter_upwards [ht] with i hi
  intro F hf hs T hm v
  rw [← pooled]
  exact hi _ (NativeTag.onMasks i _ (gates i F T hf v)) T hm (few i F T (hs _ hm) v)

theorem summary (k : ℕ) (F : Prog k) {a m : ℕ} (h : Summary k F m) :
    Family k a m F := fun T _ ↦ short k F T h

end

end FormalProof4FHE.LWE.GSWOneCircular.LabelledBlock

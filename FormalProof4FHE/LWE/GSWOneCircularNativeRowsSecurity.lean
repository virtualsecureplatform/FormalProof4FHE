import FormalProof4FHE.LWE.GSWOneCircularNativeRowsSections

/-! # One-way communication given the shared mask and body data -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeRows
open Prediction NativeMoment
open NativeCube (Balanced mean_power)
open NativeBias (sampleAt table_add)
open LeftoverHash (binarySubsetSum)

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Extrapolate (score)
local notation "Mask" => PlantedMasks.Mask k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "GroupN" => Finset (Fin (dimension k))

open NativeShift (table)
variable {u w a b : ℕ}
local notation "π₀" => (Fin u ⊕ Fin w) ≃ Fin (dimension k)
local notation "Part" => Fin u → HelperEntropy.Image k

def change (I : GroupN) (s : Ks) : Obs :=
  ((adjust k I (record k I s)).1, upperPart k I s)

theorem change_approx (D : offer) (I : GroupN) :
    Approximate k D (change k I) (penalty k) := by
  intro s
  have h : observeBody k D s (body k I s + upperPart k I s) =
      score (translated k s (change k I s)) D := by
    rw [change,adjust,← translate_body,vecMul_transpose,body,proxy,mulVec_mulVec]
  rw [← h]
  exact erase_lower k D I s

theorem constant_mask (π : π₀) (y : Bits w) (x x' : Bits u) :
    (change k (chosen π) (put π y x)).1 = (change k (chosen π) (put π y x')).1 := by
  have he : record k (chosen π) (put π y x) = record k (chosen π) (put π y x') := by
    funext i
    exact outside π y x x' i.val (Finset.mem_compl.mp i.property)
  simp only [change,he]

/-- Given the shared data, send a label from the full masks to a test
that has all the bodies. A separate representation can be used for
each value of the shared data. -/
def Summary (I : GroupN) (b : ℕ) (D : offer) :=
  ∀ (A₀ : Mask) (c₀ : Body),
    ∃ (R : Type) (_ : Fintype R) (p : R → ℝ)
      (L : R → Mask → Bits b) (V : R → Bits b → Body → ℝ),
      (∀ r, 0 ≤ p r) ∧ (∑ r, p r) = 1 ∧ (∀ r i c, |V r i c| ≤ 1) ∧
      ∀ A c, publicMask k I A = A₀ → expose k I c = c₀ →
        Pr[= true | D (save (A,c))].toReal = ∑ r, p r * V r (L r A) c

theorem section_inputs (π : π₀) (X : (Part) → Obs) (y : Bits w)
    (hA : ∀ v, publicMask k (chosen π) (X v).1 = publicMask k (chosen π) (X 0).1)
    (hB : ∀ v, (X v).2 = (X 0).2) :
    ∃ (A : (Part) → Mask) (c : Bits u → Body) (A₀ : Mask) (c₀ : Body),
      (∀ v, publicMask k (chosen π) (A v) = A₀) ∧
      (∀ x, expose k (chosen π) (c x) = c₀) ∧
      ∀ v x, X v + change k (chosen π) (put π y x) = (A v,c x) := by
  let Z := change k (chosen π)
  let A := fun r ↦ (X r).1 + (Z (put π y (fun _ ↦ false))).1
  let c := fun x ↦ (X 0).2 + (Z (put π y x)).2
  have hm (r : Part) : publicMask k (chosen π) (A r) =
      publicMask k (chosen π) (A 0) := by
    simp only [A,mask_add,hA r]
  have hc (x) : expose k (chosen π) (c x) = expose k (chosen π) (X 0).2 := by
    simp only [c,Z,change,expose_add,cancel_upper,add_zero]
  exact ⟨A,c,_,_,hm,hc,fun r x ↦
    Prod.ext (congrArg ((X r).1 + ·) (constant_mask k π y x _))
      (congrArg (· + (Z (put π y x)).2) (hB r))⟩

theorem sections_summary (π : π₀) {D : offer} (h : Summary k (chosen π) b D) :
    Sections k π b (table k D (change k (chosen π))) := by
  intro X y hA hB
  obtain ⟨A,c,A₀,c₀,hm,hc,hx⟩ := section_inputs k π X y hA hB
  obtain ⟨R,hR,p,L,V,hp,hs,hv,he⟩ := h A₀ c₀
  refine ⟨R,hR,p,fun i r x ↦ V i (L i (A r)) (c x),hp,hs,fun i ↦ ?_,?_⟩
  · exact ⟨Bits b,inferInstance,fun r ↦ L i (A r),fun l x ↦ V i l (c x),
      by simp [Bits],fun _ _ ↦ hv _ _ _,fun _ _ ↦ rfl⟩
  intro r x
  simp only [NativeShift.table,hx]
  exact he _ _ (hm r) (hc x)

end

/-! ## Security from a summary of a vanishing fraction of mask rows -/

section

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open HelperEntropy
open NativeHints
open NativeAux

open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Mini.Remix (atRoot smaller)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
variable (k : ℕ)
local notation "N" => dimension k
local notation "offer" => ViewObserver k

open IntervalCover.Circuit.Gates.Decode (queryPoly)
open Extrapolate (score)
local notation "GroupN" => Finset (Fin (dimension k))

open NativeCube (Enough)
variable {a b : ℕ}

theorem feasible {I : GroupN} {D : offer} (h : Summary k I b D)
    (ha : 0 < a) (hv : Enough k (2*a))
    (hp : b+2^(2*a)*(2*NativeAux.bits k+k) ≤ a*I.card) :
    Feasible k D (penalty k) := by
  obtain ⟨π,hπ⟩ := layout_subset k I rfl
  have he : chosen π = I := hπ
  rw [← he] at h
  exact ⟨I.card,_,π,a,b,_,ha,hv,hp,change_approx k D _,sections_summary k π h⟩

theorem summary_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, ∃ (I : Finset (Fin (dimension i))) (a b : ℕ),
      Summary i I b (D i) ∧ 0 < a ∧ Enough i (2*a) ∧
      b+2^(2*a)*(2*NativeAux.bits i+i) ≤ a*I.card) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply secure hl P D hd penalty penalty_small
  filter_upwards [h] with i hi
  obtain ⟨I,a,b,hD,ha,hv,hp⟩ := hi
  exact feasible i hD ha hv hp

def rows (i a : ℕ) := 2^(2*a)*(2*NativeAux.bits i+i)
def allowance (i a : ℕ) := (a-1)*rows i a

def block (a : ℕ) : GroupN :=
  Finset.univ.map (Fin.castLEEmb (Nat.min_le_right (rows k a) N))

theorem enough {a : ℕ} (ha : a ≤ order k) : Enough k (2*a) := by
  apply le_trans _ (NativeMoment.valid k).2.1
  exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 ha)) _

theorem few_rows (c : ℕ) : ∀ᶠ i in atTop, c * rows i (order i) ≤ dimension i := by
  filter_upwards [vanishing c] with i hi
  exact (Nat.mul_le_mul_left _ (NativeMoment.valid i).2.2.2).trans hi

theorem fits (ha : 0 < a) (hu : rows k a ≤ N) :
    allowance k a + 2^(2*a)*(2*NativeAux.bits k+k) ≤ a*(block k a).card := by
  rw [block,Finset.card_map,Finset.card_univ,Fintype.card_fin,min_eq_left hu]
  change (a-1)*rows k a + rows k a ≤ _
  rw [← Nat.succ_mul,show (a-1).succ = a by omega]

theorem block_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (a : ℕ → ℕ)
    (ha : ∀ᶠ i in atTop, 0 < a i ∧ a i ≤ order i)
    (h : ∀ᶠ i in atTop, Summary i (block i (a i)) (allowance i (a i)) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply summary_secure hl P D hd
  filter_upwards [h,ha,few_rows 1] with i hi he hn
  rw [one_mul] at hn
  refine ⟨_,_,_,hi,he.1,enough i he.2,fits i he.1 (le_trans ?_ hn)⟩
  unfold rows
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 he.2))

/-- A summary with one bit per selected row. Only the top digits of
16(2g+k) mask rows and one short body digit per internal pair are private
to the two sides. -/
theorem short_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, Summary i (block i 2) (rows i 2) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply block_secure hl P D hd (fun _ ↦ 2)
  · exact (NativeAdvice.order_grows 2).mono (fun _ hi ↦ ⟨by decide,hi⟩)
  simpa only [allowance,show (2:ℕ)-1 = 1 by decide,one_mul] using h

theorem growing_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (h : ∀ᶠ i in atTop, Summary i (block i (order i)) (allowance i (order i)) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) :=
  block_secure hl P D hd order (Eventually.of_forall fun i ↦ ⟨(NativeMoment.valid i).1,le_rfl⟩) h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeRows

import FormalProof4FHE.LWE.GSWOneCircularTypicalPairsInterval

/-! # A polynomial label on any hidden block at the reduced dimension -/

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

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => Correction.Affine.Body k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))
local notation "χ" => fresh k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "pen" => NativeHints.penalty k

local notation "Fee" P:arg => Polynomial.eval k (queryPoly (NativeFixedBody.budget P))

def Few (T : SetK) (m : ℕ) (D : O) :=
  ∀ b : Y, ∃ (L : Type) (_ : Fintype L), Fintype.card L ≤ m ∧
    ∃ a : Ks → L, ∀ s t, record k T s = record k T t → a s = a t →
      centered k D (b + upperPart k T s) = centered k D (b + upperPart k T t)

noncomputable def phase (T : SetK) (s : Ks) := body k T s + upperPart k T s

noncomputable def translate (T : SetK) (s : Ks) := Equiv.addRight (upperPart k T s)

theorem local_rows {d m : ℕ} {D : O} {T : SetK} (ht : d ≤ T.card) (hf : Few k T m D)
    (b : Y) : Local k d m D (phase k T) (translate k T) b := by
  obtain ⟨L,hL,hm,a,ha⟩ := hf b
  let tag : Ks → NativeHints.Label k T × L := fun s ↦ (record k T s,a s)
  refine ⟨T,ht,L,hL,hm,a,fun l _ ↦ (gadgetBlock k * NativeHints.linear k T l).transpose,
    fun _ _ ↦ 0,fun l y ↦ b + upperPart k T (Function.invFun tag (l,y)),?_⟩
  intro s
  constructor
  · simp only [phase,translate,Equiv.coe_addRight,body,NativeHints.proxy,mulVec_mulVec,
      vecMul_transpose]
    abel
  have h : tag s = tag (Function.invFun tag (tag s)) := Function.apply_invFun_apply.symm
  exact ha s _ (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem comparison (D : O) (T : SetK) :
    adv D ≤ pen + total k D (phase k T) + total k D (fun _ ↦ 0) := by
  refine (NativeHints.actual_le k D).trans (le_trans (NativeTag.comparison k D) ?_)
  refine add_le_add ?_ le_rfl
  unfold total
  conv_rhs => lhs; rw [← Finset.expect_const (s := Finset.univ (α := Ks)) Finset.univ_nonempty pen]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  split
  · unfold deviation
    have h := FreshBlockMean.discard k D T s 0
    rw [add_zero,add_zero,FreshBlockMean.score_eq,FreshBlockMean.score_eq] at h
    exact (abs_sub_le _ _ _).trans (add_le_add h le_rfl)
  exact le_add_of_nonneg_left (FreshBlockMean.penalty_nonneg _)

theorem finite (P : Polynomial ℕ) {d m : ℕ} {δ : ℝ}
    (hp : Price k χ d (Fee P) m δ) (hδ : 0 ≤ δ)
    {D : O} (hD : OnMasks k D (P.eval k))
    {T : SetK} (ht : d ≤ T.card) (hf : Few k T m D) :
    adv D ≤ pen + N*δ + N*δ := by
  have hc := local_rows k ht hf
  have hx := NativeTag.mean k P hp hδ D hD _ _ hc
  have hy := NativeTag.mean k P hp hδ D hD _ _ (NativeTag.zero_local k D _ _ hc)
  exact (comparison k D T).trans (add_le_add (add_le_add le_rfl hx) hy)

end

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

theorem bounds (d : ℕ → ℕ) (hd : ∀ i, d i ≤ dimension i) (hl : Hard d)
    (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
    ∀ᶠ i in atTop, ∀ D : ViewObserver i, OnMasks i D (P.eval i) →
      ∀ T : Finset (Fin (dimension i)), d (atRoot i) ≤ T.card →
        Few i T (J.eval i) D → Adv i D ≤ ε i := by
  obtain ⟨δ,hδ,h⟩ := NativeScale.pricing d hd hl (queryPoly (NativeFixedBody.budget P)) J
  have he : negligible (fun i ↦ ENNReal.ofReal ((dimension i:ℝ)*δ i)) := by
    simpa only [size_eq] using scaled size hδ
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small he) he,?_⟩
  filter_upwards [h] with i hi
  exact fun _ hD _ ht hf ↦ finite i P hi.2 hi.1 hD ht hf

end

end FormalProof4FHE.LWE.GSWOneCircular.LabelledBlock

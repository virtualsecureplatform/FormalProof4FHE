import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeHardness

/-! # Visible public digits at any divisor of the rotation width -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

attribute [local instance] unit_modulus
local notation "W" => GSWOneCircular.weight k
variable {r : ℕ} [NeZero r] (hr : r ∣ GSWOneCircular.weight k)
local notation "U" => ZMod r
local notation "wordAt" => Disclosure.Selective.Counts.entry k

def residue : R →+* U := (ZMod.castHom hr U).comp (Disclosure.Selective.Counts.low k)

def boundary (X : Batch k) := ∃ j : J, ∃ b : Bool,
  residue k hr (wordAt X j) = if b then -1 else 0

def step (z : U) := flatBatch k (↑z.val)

theorem step_eq (X : Batch k) (j : J) (z : U) :
    residue k hr (wordAt (rotate k (step k z) X) j) = residue k hr (wordAt X j) + z := by
  simp only [residue,RingHom.comp_apply,step,flat_low,map_add,map_natCast,ZMod.natCast_zmod_val]

noncomputable def loss (r : ℕ) := ((2:ℝ) * (N+1) * M) / r

theorem boundary_count (X : Batch k) :
    (expectation ($ᵗ U) fun z ↦ if boundary k hr (rotate k (step k z) X) then (1:ℝ) else 0) ≤
    loss k r := by
  let g : (J) × Bool → U := fun a ↦ (if a.2 then -1 else 0) - residue k hr (wordAt X a.1)
  have hs : (Finset.univ.filter fun z ↦ boundary k hr (rotate k (step k z) X)) ⊆
      Finset.univ.image g := by
    intro z hz
    obtain ⟨j,b,h⟩ := (Finset.mem_filter.mp hz).2
    rw [step_eq] at h
    refine Finset.mem_image.mpr ⟨(j,b),Finset.mem_univ _,?_⟩
    exact sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using h.symm)
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,ZMod.card,loss]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_image_le)) ?_
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact le_of_eq (by ring)


theorem boundary_bound :
    (expectation (key s) fun X ↦ if boundary k hr X then (1:ℝ) else 0) ≤
      loss k r + penalty k := by
  let F := fun z : U ↦ expectation (key s) fun X ↦
    if boundary k hr (rotate k (step k z) X) then (1:ℝ) else 0
  let a := expectation (key s) fun X ↦ if boundary k hr X then (1:ℝ) else 0
  have h : a ≤ expectation ($ᵗ U) F + penalty k := by
    rw [← expectation_const ($ᵗ U) a,← expectation_const ($ᵗ U) (penalty k),
      ← expectation_add]
    apply Span.mono_E
    intro z
    exact rotation_loss k s (step k z) (boundary k hr)
  apply h.trans
  refine add_le_add ?_ le_rfl
  unfold F
  rw [swap ($ᵗ U),← expectation_const (key s) (loss k r)]
  exact Span.mono_E _ (boundary_count k hr)


def cut (x : R) := x - ((residue k hr x).val : R)

def observe (X : Batch k) (j : J) : R :=
  if j.2 ∈ Set.range (allRows k) then cut k hr (wordAt X j) else wordAt X j

theorem cut_step (x z : R) (hz : signedDigit k z)
    (h0 : residue k hr x ≠ 0) (h1 : residue k hr x ≠ -1) :
    cut k hr (x + z) = cut k hr x := by
  have ha := (residue k hr x).val_lt
  have hp : 0 < (residue k hr x).val := Nat.pos_of_ne_zero (fun h ↦ h0 (by rw [← ZMod.natCast_zmod_val (residue k hr x),h,Nat.cast_zero]))
  have hu : (residue k hr x).val + 1 < r := by
    by_contra! h
    have he : (residue k hr x).val + 1 = r := by omega
    have hc := congrArg (Nat.cast : ℕ → U) he
    rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val,ZMod.natCast_self] at hc
    exact h1 (eq_neg_of_add_eq_zero_left hc)
  rw [cut,cut,map_add]
  rcases hz with rfl|rfl|rfl
  · rw [map_zero,add_zero,add_zero]
  · have he : residue k hr x + 1 = (↑((residue k hr x).val + 1 : ℕ) : U) := by simp
    rw [map_one,he,ZMod.val_natCast_of_lt hu,Nat.cast_add,Nat.cast_one]
    abel
  have he : residue k hr x + -1 = (↑((residue k hr x).val - 1 : ℕ) : U) := by
    rw [Nat.cast_sub hp,Nat.cast_one,ZMod.natCast_zmod_val,sub_eq_add_neg]
  rw [map_neg,map_one,he,ZMod.val_natCast_of_lt (by omega),Nat.cast_sub hp,Nat.cast_one]
  abel


theorem stable (B : Batch k) (hb : onPublic k B) (X : Batch k) (hx : ¬boundary k hr X) :
    rotate k B X = X + B ∧ observe k hr (X+B) = observe k hr X := by
  have hh : ¬border k X := by
    rintro ⟨j,b,h⟩
    apply hx
    refine ⟨j,b,?_⟩
    simp only [residue,RingHom.comp_apply,h,apply_ite (ZMod.castHom hr U),map_neg,map_one,map_zero]
  refine ⟨rotation_exact k B hb X hh,?_⟩
  funext j
  have he : wordAt (X+B) j = wordAt X j + wordAt B j := by rcases j with ⟨_|i,c⟩ <;> rfl
  unfold observe
  rw [he]
  split
  · exact cut_step k hr _ _ (hb j).1 (fun h ↦ hx ⟨j,false,h⟩) (fun h ↦ hx ⟨j,true,h⟩)
  next h => rw [(hb j).2 h,add_zero]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS.Fine

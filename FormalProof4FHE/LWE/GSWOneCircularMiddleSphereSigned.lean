import FormalProof4FHE.LWE.GSWOneCircularMiddleSphereMessages
import FormalProof4FHE.LWE.GSWOneCircularSparseCliqueSecurity

/-! # A smaller change confined to pairs of distinct coordinates -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (sphere flip_eq flip_inv)
open FreshSphere renaming flip → turn
open NativeShort (dif mem_dif)
open NativeBlock (Price)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open SparseClique (direction sign cross slope translate shift supports)
open NativeHints (observeBody)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (signal_product)
open StoredParity.Circuit (Circular)
open NativeResize (query query_gate query_fresh query_fair)
open NativeHints (translated as_message)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wires" => StoredParity.Circuit.wires k
local notation "Pub" => publicSamples k
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => modulus k
local notation "Rows" => Finset (Fin (dimension k))

local notation "sig" => StoredParity.signal (native k) (publicSamples k)
local notation "fix" => observe k
local notation "adj" => observeBody k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

theorem direction_eq (s : Ks) (U : Rows) :
    direction Q s U = binaryEmbed s - binaryEmbed (turn s U) := by
  funext i
  by_cases hi : i ∈ U <;> cases hs : s i <;> simp [direction,sign,FreshSphere.flip,binaryEmbed,hi,hs]

theorem convert (s : Ks) (U : Rows) (D : offer) (z : Y) :
    adj D s (sig s - shift k s U + z) =
      score (translated k s (translate k (binaryEmbed (turn s U)) z)) D := by
  rw [shift,direction_eq,← signal_product,← mulVec_sub,SparseClique.linearize,
    mulVec_sub,translate,← NativeHints.translate_body,vecMul_transpose,mulVec_mulVec]
  rw [sub_eq_add_neg,add_assoc]

noncomputable def changes (j : ℕ) (D : offer) (z : Y) :=
  𝔼 s, 𝔼 U ∈ supports N j, |adj D s (sig s - shift k s U + z) - fix D s (blank k)|

theorem changed_eq (j : ℕ) (D : offer) (z : Y) :
    changes k j D z = 𝔼 c, 𝔼 s ∈ sphere c j,
      |score (translated k s (translate k (binaryEmbed c) z)) D -
        score (translated k s (stamp (native k) Pub (blank k))) D| := by
  rw [swap]
  simp only [changes,convert,as_message,shell,supports]

noncomputable def movement (j : ℕ) (D : offer) :=
  |𝔼 s, (fix D s s - 𝔼 U ∈ supports N j, adj D s (sig s - shift k s U))|

theorem close (j : ℕ) (hj : j ≤ N) (D : offer) : |adv D - movement k j D| ≤ changes k j D 0 := by
  rw [NativeHints.advantage_eq,movement]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect ?_)
  intro s _
  have hs : (supports N j).Nonempty :=
    Finset.card_pos.mp (by rw [SparseClique.size]; exact Nat.choose_pos hj)
  rw [sub_sub_sub_cancel_left]
  conv_lhs => arg 1; rhs; rw [← Finset.expect_const hs (fix D s (blank k))]
  rw [← Finset.expect_sub_distrib]
  simp only [add_zero]
  exact Finset.abs_expect_le _ _

end

theorem bound (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, ∀ j, dims (atRoot i) ≤ 2*j →
        dims (atRoot i) ≤ 2*(dimension i-j) → j ≤ dimension i →
        ∀ D, Mixture (StoredParity.Circuit.wires i) D (P.eval i) → ∀ z, changes i j D z ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := prior dims hd hl P 1
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h] with i hi
  intro j hj hu hr D hD z
  rw [changed_eq]
  refine Finset.expect_le Finset.univ_nonempty fun c _ ↦ ?_
  exact hi c j hj hu hr Unit (fun _ ↦ ()) (by simp) (fun _ ↦ D) (fun _ ↦ hD)
    (fun _ ↦ translate i (binaryEmbed c) z)
    (fun _ ↦ stamp (native i) (publicSamples i) (blank i))

theorem signed (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, ∀ j, radius i ≤ j → j + radius i ≤ dimension i →
        ∀ D, Mixture (StoredParity.Circuit.wires i) D (P.eval i) → ∀ z, changes i j D z ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := bound twoWidths twoWidths_fits hl P
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h] with i hi
  intro j hj hu
  have hr : twoWidths (atRoot i) = 2 * radius i := rfl
  exact hi j (by omega) (by omega) (by omega)

/-- The remaining comparison changes no public row, mask or direct
control, and only pairs of distinct coordinates in the selected set. -/
theorem circular_iff (hl : Hard twoWidths) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (movement i (radius i) (D i))) := by
  constructor <;> intro h P D hD
  all_goals
    obtain ⟨γ,hγ,hh⟩ := signed hl P
    refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add (h P D hD) hγ)
    filter_upwards [hh,fits_radius] with i hi hr
    apply ENNReal.ofReal_le_ofReal
    have hu := (close i (radius i) (by omega) (D i)).trans
      (hi _ le_rfl (by omega) _ (hD i) 0)
    linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2]

end FormalProof4FHE.LWE.GSWOneCircular.MiddleSphere

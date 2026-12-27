import FormalProof4FHE.LWE.GSWOneCircularPairedSphereComparison

/-! # Paired gadget security at quadratic Hamming distance -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedSphere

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
open BoundedMoment
open MiddleSphere (BlockBound layers)
open NativeExtend (medium overhead deviation lift_bound)
open NativeResize (liftTest)
open NativeCoupled (Test TwoSides Accurate sample intermediate uniform
  first second samples length_eq polynomial)

/-! ## The first key may be centered at any function of the second -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Wires" => batch (modulus k) (dimension k) ((dimension k+1)*count k) (width k)
local notation "One" => BatchTranscript (ZMod (modulus k)) (dimension k)
  ((dimension k+1)*count k) → ProbComp Bool
local notation "Box" => NativeTranspose.Interior k
local notation "Law" => sample (medium k)
local notation "Mid" => intermediate (medium k)
local notation "Wide" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))

theorem finite {δ ε : ℝ} {d b : ℕ} {E : NativeTranspose.Interior k} {D : Test k}
    (T : Finset Ks) (ht : T.Nonempty) (c : Ks → Ks) (j : Ks → ℕ)
    (hj : ∀ t ∈ T, Range N d (j t)) (hc : TwoSides k E D b)
    (hs : SphereBound k d b δ)
    (hu : ∀ F : One, Mixture Wires F b → (𝔼 t ∈ T, deviation k F t) ≤ ε) :
    (𝔼 t ∈ T, 𝔼 s ∈ sphere (c t) (j t), |Law E D s t - uniform E D|) ≤ δ + ε := by
  have h : (𝔼 t ∈ T, (δ + |Mid E D t - uniform E D|)) ≤ δ + ε := by
    rw [Finset.expect_add_distrib,Finset.expect_const ht]
    exact add_le_add le_rfl (second_general k T hu hc)
  refine le_trans ?_ h
  refine Finset.expect_le_expect fun t h' ↦ ?_
  have hn : (sphere (c t) (j t)).Nonempty := by
    rw [← Finset.card_pos,FreshSphere.card]
    exact Nat.choose_pos (hj t h').2.2
  refine (Finset.expect_le_expect fun s _ ↦
    abs_sub_le (Law E D s t) (Mid E D t) (uniform E D)).trans ?_
  rw [Finset.expect_add_distrib,Finset.expect_const hn]
  exact add_le_add (first_step k hs hc (c t) t (hj t h')) le_rfl

def Compare (T : Finset Ks) (d p : ℕ) (γ : ℝ) :=
  ∀ (c : Ks → Ks) (j : Ks → ℕ), (∀ t ∈ T, Range N d (j t)) →
    ∀ (E : Box) (D : Test k), Mixture Wide D p →
      (𝔼 t ∈ T, 𝔼 s ∈ sphere (c t) (j t), |Law E D s t - uniform E D|) ≤ γ

theorem populated {c : Ks} {j d : ℕ} (h : Range N d j) :
    (sphere c j).Nonempty := by
  rw [← Finset.card_pos,FreshSphere.card]
  exact Nat.choose_pos h.2.2

end

open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i) (hl : Hard dims)
    (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ i, Compare i Finset.univ (dims i) (P.eval i) (γ i) := by
  obtain ⟨δ,hδ,hs⟩ := ordinary dims hl (polynomial P)
  obtain ⟨ε,hε,ht⟩ := NativeCoupled.accurate (raise_dimension hd hl) (polynomial P)
  refine ⟨_,negligible_ofReal_add hδ hε,?_⟩
  intro i c j hj E D hf
  exact finite i Finset.univ Finset.univ_nonempty c j hj
    (NativeCoupled.two_sides i P E D hf) (hs i) (ht i)

theorem both (dims : ℕ → ℕ) (hl : Hard dims) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ i, ∀ (a : Bits (dimension i)) (r : ℕ), Range (dimension i) (dims i) r →
        Compare i (sphere a r) (dims i) (P.eval i) (γ i) := by
  obtain ⟨δ,hδ,hs⟩ := ordinary dims hl (polynomial P)
  refine ⟨_,negligible_ofReal_add hδ hδ,?_⟩
  intro i a r hr c j hj E D hf
  exact finite i _ (populated i hr) c j hj
    (NativeCoupled.two_sides i P E D hf) (hs i) (fun F hF ↦ hs i F hF a r hr)

/-! ## Joint labels for the paired gadget experiment -/

section

open NativeLinearHint (signals offset)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Law" => sample (medium k)

theorem advice {p d : ℕ} {γ : ℝ} (h : Compare k Finset.univ d p γ)
    (j : ℕ) (hj : Range N d j)
    (I : Type) [Fintype I] (a : Ks → Ks → I)
    (E : I → Box) (D : I → Test k) (hd : ∀ i, Mixture (signals k) (D i) p) :
    (𝔼 s, 𝔼 t ∈ sphere s j,
      |Law (E (a s t)) (D (a s t)) s t - uniform (E (a s t)) (D (a s t))|) ≤
        (Fintype.card I : ℝ) * γ := by
  let f (i : I) (s t : Ks) := |Law (E i) (D i) s t - uniform (E i) (D i)|
  have hb (i : I) : (𝔼 s, 𝔼 t ∈ sphere s j, f i s t) ≤ γ := by
    rw [MiddleSphere.swap]
    exact h id (fun _ ↦ j) (fun _ _ ↦ hj) _ _ (hd i)
  have ha (s t : Ks) : f (a s t) s t ≤ ∑ i, f i s t :=
    Finset.single_le_sum (f := fun i ↦ f i s t) (fun i _ ↦ abs_nonneg _) (Finset.mem_univ _)
  refine le_trans (Finset.expect_le_expect fun s _ ↦
    Finset.expect_le_expect fun t _ ↦ ha s t) ?_
  simp only [Finset.expect_sum_comm]
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hb i)

end

theorem menu (hl : Hard twoWidths) (P J : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ i j, (i+1)^2 ≤ j → j + (i+1)^2 ≤ dimension i →
        ∀ (I : Type) [Fintype I] (a : Bits (dimension i) → Bits (dimension i) → I),
        Fintype.card I ≤ J.eval i →
        ∀ (E : I → NativeTranspose.Interior i) (F : I → Test i),
          (∀ l, Mixture (signals i) (F l) (P.eval i)) →
          (𝔼 s, 𝔼 t ∈ sphere s j, |sample (medium i) (E (a s t)) (F (a s t)) s t -
            uniform (E (a s t)) (F (a s t))|) ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := security twoWidths twoWidths_fits hl P
  have hg : negligible (fun i ↦ ENNReal.ofReal (max (γ i) 0)) := by simpa using hγ
  refine ⟨_,scaled J hg,?_⟩
  intro i j hj hr I _ a hc E F hf
  have hh : Range (dimension i) (twoWidths i) j := by unfold Range twoWidths; omega
  refine (advice i (h i) j hh I a E F hf).trans ?_
  refine (mul_le_mul_of_nonneg_left (le_max_left (γ i) 0) (by positivity)).trans ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (le_max_right _ _)

theorem gadget (hl : Hard twoWidths) (P : Polynomial ℕ)
    (j : ℕ → ℕ) (hj : ∀ᶠ i in atTop, (i+1)^2 ≤ j i ∧ j i + (i+1)^2 ≤ dimension i)
    (F : ∀ i, Test i) (hf : NativeLinearHint.Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 s, 𝔼 t ∈ sphere s (j i), |sample (medium i) (offset i) (F i) s t -
        uniform (offset i) (F i)|)) := by
  obtain ⟨γ,hγ,h⟩ := security twoWidths twoWidths_fits hl P
  refine negligible_of_eventuallyLE ?_ hγ
  filter_upwards [hj] with i hi
  have hh : Range (dimension i) (twoWidths i) (j i) := by unfold Range twoWidths; omega
  rw [MiddleSphere.swap]
  exact ENNReal.ofReal_le_ofReal (h i id (fun _ ↦ j i) (fun _ _ ↦ hh) _ _ (hf i))

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedSphere

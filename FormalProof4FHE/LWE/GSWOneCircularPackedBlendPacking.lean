import FormalProof4FHE.LWE.GSWOneCircularPackedBlendBound

/-! # Dependence on ordered pairs under a random packing -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PackedBlend
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open CliquePacking (blockSize delta scoreGap pack)
open Interaction (Groups monomialAt)
open PackingDegree (Expansion Approximates profile)

/-! ## Reproducing sums supported on few selection bits -/

section
variable {n t : ℕ} {J : Type}

theorem linear (V : Finset J) (c : J → ℝ) (F : J → Groups n → ℝ)
    (h : ∀ j ∈ V, Reproduced t (F j)) :
    Reproduced t (fun S ↦ ∑ j ∈ V, c j * F j S) := by
  unfold Reproduced
  calc
    _ = ∑ j ∈ V, c j * forecast t (blend (F j)) := by
      simp only [forecast,blend,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm (s := V)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_comm (s := V)]
      exact Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = _ := Finset.sum_congr rfl fun j hj ↦ congrArg (c j * ·) (h j hj)

theorem average (V : Finset J) (F : J → Groups n → ℝ) (h : ∀ j ∈ V, Reproduced t (F j)) :
    Reproduced t (fun S ↦ 𝔼 j ∈ V, F j S) := by
  have hh := linear V (fun _ ↦ (V.card:ℝ)⁻¹) F h
  simpa only [← Finset.mul_sum,Finset.expect_eq_sum_div_card,div_eq_inv_mul] using hh

theorem depends {T : Groups n} (ht : T.card ≤ reach t) (f : Groups n → ℝ)
    (h : ∀ S, f S = f (S ∩ T)) : Reproduced t f := by
  have he (S : Groups n) : f S =
      ∑ U ∈ T.powerset, Interaction.coeff f U * monomialAt U S := by
    rw [h S,Interaction.expand f (S ∩ T)]
    have hg : T.powerset = Finset.univ.filter (fun U ↦ U ⊆ T) := by ext; simp
    rw [hg,Finset.sum_filter]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    by_cases hu : U ⊆ T <;> simp [monomialAt,Finset.subset_inter_iff,hu]
  rw [funext he]
  refine linear _ _ _ fun U hu ↦ ?_
  exact (sub_eq_zero.mp (vanishing t U
    ((Finset.card_le_card (Finset.mem_powerset.mp hu)).trans ht))).symm

theorem polynomial (f : Groups n → ℝ) (P : Polynomial ℝ)
    (hp : P.natDegree ≤ reach t) (h : ∀ x, blend f x = P.eval x) :
    Reproduced t f := by
  have hz : blend f 0 = f ∅ := by
    unfold blend
    rw [Finset.sum_eq_single_of_mem ∅ (Finset.mem_univ _)]
    · simp [massAt]
    intro S _ hs
    simp [massAt,zero_pow (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hs))]
  unfold Reproduced
  rw [← hz,funext h,reproduce P hp]

end

/-! ## A signed comparison over independent selections in a pair packing -/

section
variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (noise k)
local notation "Y" => Affine.Body k
local notation "modes" u:arg => Fin u → Finset (Fin (dimension k)) → Bits (dimension k)
local notation "Packs" u:arg => pack (dimension k) (blockSize k) (Fin u)

variable {u t r b : ℕ} {ε η : ℝ}

theorem expand {F : Y → ℝ} (hf : Expansion k r F) (hr : r ≤ reach t)
    (a : modes u) (v : Y) : Reproduced t (profile k a F v) := by
  obtain ⟨J,hJ,V,G,hg,he⟩ := hf
  refine average (Packs u) (fun H S ↦ F (delta k a H S + v)) fun H hH ↦ ?_
  have hp := CliquePacking.mem.mp hH
  let g (j : J) (S : Groups u) := G j (delta k a H S + v)
  have hh := linear Finset.univ (fun _ ↦ 1) g (t := t) fun j _ ↦
    depends (((PairPacking.hits hp (V j)).trans (hg j).1).trans hr) _
      (fun S ↦ PackingDegree.restrict k (hg j).2 H a S v)
  simp only [he]
  simpa only [g,one_mul] using hh

theorem selected (hs : CliquePacking.Fits k u) (hu : SparseSigns.Bound k b ε)
    (a : modes u) {D : offer} (hd : Mixture wire D b) (v : Y)
    (S : Groups u) (hS : S.Nonempty) : |profile k a (scoreGap k D) v S| ≤ ε :=
  (Finset.abs_expect_le _ _).trans (CliquePacking.joint k (by simpa using hs) hu a hS hd v)

theorem finite (ht : 2 ≤ t) (hn : draws t ≤ u) (hs : CliquePacking.Fits k u)
    (hu : SparseSigns.Bound k b ε) (he : 0 ≤ ε) (a : modes u) {D : offer}
    (hd : Mixture wire D b) (v : Y) (hr : r ≤ reach t)
    (ha : Approximates k r (scoreGap k D) η) :
    |scoreGap k D v| ≤ η + 2 * ((t:ℝ)^8 * (ε + η)) := by
  obtain ⟨G,hG,hc⟩ := ha
  rw [← PackingDegree.origin k hs a (scoreGap k D) v]
  refine bound ht hn _ _ he (selected k hs hu a hd v) (expand k hG hr a v) fun S ↦ ?_
  rw [profile,profile,← Finset.expect_sub_distrib]
  exact (Finset.abs_expect_le _ _).trans
    (Finset.expect_le (CliquePacking.supply k (by simpa using hs)) fun _ _ ↦ hc _)

theorem comparison (ht : 2 ≤ t) (hn : draws t ≤ u) (hs : CliquePacking.Fits k u)
    (hu : SparseSigns.Bound k b ε) (he : 0 ≤ ε) (a : modes u) {D : offer}
    (hd : Mixture wire D b) :
    let R := |remainder t (profile k a (scoreGap k D) 0)|
    let B := IntervalTriangle.baseline k D
    let E := (t:ℝ)^8 * ε
    (adv) D ≤ B + 2 * (R + E) ∧ R ≤ 2 * ((adv) D + B) + E := by
  obtain ⟨ha,hb⟩ := tail ht hn _ he (selected k hs hu a hd 0)
  rw [PackingDegree.origin k hs] at ha hb
  have hc := abs_le.mp (PackingDegree.reference k D)
  dsimp only
  constructor <;> linarith only [ha,hb,hc.1,hc.2]

end

end FormalProof4FHE.LWE.GSWOneCircular.PackedBlend

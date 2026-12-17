import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationMatching

/-! # Revealing the permuted plaintext and an additional short label -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

abbrev Coins (j : ℕ) := Bits (depth j * scale j ^ 3)

variable {q : ℕ}

noncomputable def selected (reader : Fin q → Secret k → ViewObserver k)
    (f₀ f₁ : Fin q → Secret k → Secret k) (pick : Secret k → Coins k → Fin q) :=
  𝔼 s, 𝔼 c,
    let y := s ∘ parallelSwap k c
    let i := pick s c
    |observe k (reader i y) s (f₀ i y) - observe k (reader i y) s (f₁ i y)|

theorem selected_bound (reader : Fin q → Secret k → ViewObserver k)
    (f₀ f₁ : Fin q → Secret k → Secret k) (pick : Secret k → Coins k → Fin q) :
    selected k reader f₀ f₁ pick ≤
      ∑ i, ((𝔼 s, trials k (reader i) (f₀ i) s) + (𝔼 s, trials k (reader i) (f₁ i) s)) := by
  simp only [selected,trials,← Finset.expect_add_distrib]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_le_expect fun c _ ↦ ?_
  let y := s ∘ parallelSwap k c
  let v := fun i t ↦ observe k (reader i y) s t
  let b := fun i ↦ |v i (f₀ i y) - v i (blank k)| + |v i (f₁ i y) - v i (blank k)|
  refine le_trans ?_ (Finset.single_le_sum (f := b)
    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ (pick s c)))
  unfold b
  rw [abs_sub_comm (v _ (f₁ _ y))]
  exact abs_sub_le _ _ _

theorem auxiliary (hl : Hard depth) (P Q : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ j (reader : Fin (Q.eval j) → Secret j → ViewObserver j),
        (∀ i y, Within P j (reader i y)) →
        ∀ f₀ f₁ pick, selected j reader f₀ f₁ pick ≤ δ j := by
  obtain ⟨ε,he,hu⟩ := coin_security hl P
  refine ⟨_,scaled Q (negligible_ofReal_add he he),?_⟩
  intro j reader h f₀ f₁ pick
  refine (selected_bound j reader f₀ f₁ pick).trans ?_
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦
      add_le_add (hu j (reader i) (h i) (f₀ i)) (hu j (reader i) (h i) (f₁ i)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation

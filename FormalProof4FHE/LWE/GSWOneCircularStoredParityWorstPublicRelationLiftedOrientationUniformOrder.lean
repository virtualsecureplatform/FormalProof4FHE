import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationReach

/-! # A common growing cutoff for all observers of the same circuit budget -/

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
variable (hl : Hard dimension) (P : Polynomial ℕ)

include hl in
theorem uniform_mass :
    ∃ a : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (a j)) ∧
      ∀ j (O : ViewObserver j), Within P j O → massAbs (centered j O) ≤ a j := by
  obtain ⟨δ,hδ,hu⟩ := fixed_secure hl P
  refine ⟨_,scaled (size+1) hδ,?_⟩
  intro j O ho
  rw [Polynomial.eval_add,Polynomial.eval_one,size_eq,Nat.cast_add,Nat.cast_one]
  refine (mass_bound j _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦
    Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hu j _ ho _

variable (ε : ℕ → ℝ) (he : negligible (fun j ↦ ENNReal.ofReal (ε j)))

include hl he in
theorem uniform_order :
    ∃ (r : ℕ → ℕ) (a : ℕ → ℝ), Tendsto r atTop atTop ∧
      negligible (fun j ↦ ENNReal.ofReal (a j)) ∧
      ∀ᶠ j in atTop, ∀ (O : ViewObserver j), Within P j O →
        (∀ (f : Equiv.Perm (Fin (dimension j)) → ℝ), LocalSum (r j) f →
          massAbs (fun σ ↦ f σ - centered j O σ) ≤ ε j → ∀ σ, |f σ|^2 ≤ a j) ∧
        (0 ≤ ε j → Mixed (r j + 1) [] (centered j O) (ε j) →
          ∀ σ, |centered j O σ|^2 ≤ a j) := by
  obtain ⟨a,ha,hu⟩ := uniform_mass hl P
  let b := fun j ↦ a j + ε j
  have hb : negligible (fun j ↦ ENNReal.ofReal (b j)) := negligible_ofReal_add ha he
  refine ⟨reach b,b,unbounded b hb,hb,?_⟩
  filter_upwards [reach_bound b hb] with j hj
  intro O ho
  constructor
  · intro f hf hm σ
    exact local_approximation j O b hf (add_le_add (hu j O ho) hm) hj σ
  intro hn hm σ
  exact square_bound j b hn hm (by rw [add_comm]; exact add_le_add (hu j O ho) le_rfl) hj σ

include hl he in
theorem secure_of_approximation :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ O : ∀ j, ViewObserver j, Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P →
      (∀ᶠ j in atTop, ∃ f : Equiv.Perm (Fin (dimension j)) → ℝ,
        LocalSum (r j) f ∧ massAbs (fun σ ↦ f σ - centered j (O j) σ) ≤ ε j ∧
          |centered j (O j) 1 - f 1| ≤ ε j) →
      negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
        (publicSamples j) (fresh j) (O j))) := by
  obtain ⟨r,a,hr,ha,hu⟩ := uniform_order hl P ε he
  refine ⟨r,hr,?_⟩
  intro O ho hf
  let x := fun j ↦ max (|centered j (O j) 1| - ε j) 0
  have hx : negligible (fun j ↦ ENNReal.ofReal (x j)) := by
    refine SearchFiber.decay_of_square x (fun _ ↦ le_max_right _ _) ?_
    refine negligible_of_eventuallyLE ?_ ha
    filter_upwards [hf,hu] with j hj h
    obtain ⟨f,hf,hm,hi⟩ := hj
    have hd : x j ≤ |f 1| := max_le (by linarith only [abs_sub_abs_le_abs_sub (centered j (O j) 1) (f 1),hi]) (abs_nonneg _)
    exact ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (le_max_right _ _) hd 2).trans
      ((h _ (ho j)).1 f hf hm 1))
  refine negligible_of_le ?_ (negligible_ofReal_add hx he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  rw [original_order]
  exact sub_le_iff_le_add.mp (le_max_left _ _)

include hl he in
theorem secure_of_mixed :
    ∃ r : ℕ → ℕ, Tendsto r atTop atTop ∧
      ∀ O : ∀ j, ViewObserver j, Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Small O P →
      (∀ᶠ j in atTop, 0 ≤ ε j ∧ Mixed (r j + 1) [] (centered j (O j)) (ε j)) →
      negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
        (publicSamples j) (fresh j) (O j))) := by
  obtain ⟨r,a,hr,ha,hu⟩ := uniform_order hl P ε he
  refine ⟨r,hr,?_⟩
  intro O ho hf
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_eventuallyLE ?_ ha
  filter_upwards [hf,hu] with j hj h
  rw [original_order]
  exact ENNReal.ofReal_le_ofReal ((h _ (ho j)).2 hj.1 hj.2 1)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation

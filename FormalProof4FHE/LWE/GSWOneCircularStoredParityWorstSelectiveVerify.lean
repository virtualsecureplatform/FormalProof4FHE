import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveFeed

/-! # Checking a decoder output without knowing the secret -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift binary_cost)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (swap)
open Correction.Affine.Rigidity.Public.Rows.Projection (raw)
open GSWMixedStoredView

open Correction.Affine.Rigidity.Public.Rows.Projection
open Correction.Affine.Rigidity.Public.Rows (Coords)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => size k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "VecN" => Fin N → R



local notation "M" => count k
local notation "AType" => Table k
local notation "HType" => Matrix (Fin D) (Fin M) R
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
variable (I : Fin (count k) → Bool) (f : Guess k)
variable {U : Type} (tag : Secret k → U) (P : U → Table k) (out : U → Body k)


theorem fixed_small (s : Secret k) (a : ℕ) : SmallFinder k (fun _ ↦ s) a :=
  fun i ↦ (Builds.constant _ (s i)).budget (Nat.zero_le _)

theorem best_exists (a : ℕ) :
    ∃ F : Finder k, ∃ s : Secret k, SmallFinder k F a ∧
      ∀ G t, SmallFinder k G a →
        collisionRate k (fun _ ↦ t) G ≤ collisionRate k (fun _ ↦ s) F := by
  let A := Finset.univ.filter (fun p : Finder k × Secret k ↦ SmallFinder k p.1 a)
  let s : Secret k := fun _ ↦ false
  have ha : A.Nonempty := ⟨(fun _ ↦ s,s),Finset.mem_filter.mpr ⟨Finset.mem_univ _,fixed_small k s a⟩⟩
  obtain ⟨p,hp,hm⟩ := Finset.exists_max_image A
    (fun p ↦ collisionRate k (fun _ ↦ p.2) p.1) ha
  exact ⟨p.1,p.2,(Finset.mem_filter.mp hp).2,fun G t h ↦
    hm (G,t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩

noncomputable def peak (a : ℕ) :=
  collisionRate k (fun _ ↦ (best_exists k a).choose_spec.choose) (best_exists k a).choose

theorem peak_small (hl : Hard depth) (B : Polynomial ℕ) :
    negligible (fun j ↦ ENNReal.ofReal (peak j (B.eval j))) :=
  collision_secure hl B (fun j _ ↦ (best_exists j (B.eval j)).choose_spec.choose)
    (fun j ↦ (best_exists j (B.eval j)).choose) (fun j ↦ fixed_small j _ _)
    (fun j ↦ (best_exists j (B.eval j)).choose_spec.choose_spec.1)

variable (L : Secret k → Finder k)

noncomputable def verifyRate :=
  expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
    if binaryEmbed (L s C) ᵥ* C = binaryEmbed s ᵥ* C then (1:ℝ) else 0

noncomputable def correctRate :=
  expectation ($ᵗ CType) fun C ↦ expectation ($ᵗ Secret k) fun s ↦
    if L s C = s then (1:ℝ) else 0

theorem check_bounds {a : ℕ} (hl : ∀ s, SmallFinder k (L s) a) :
    correctRate k L ≤ verifyRate k L ∧ verifyRate k L ≤ correctRate k L + peak k a := by
  unfold correctRate verifyRate
  constructor
  · apply Span.mono_E
    intro C
    apply Span.mono_E
    intro s
    by_cases he : L s C = s
    · simp [he]
    rw [ite_eq_right he]
    split <;> norm_num
  rw [swap ($ᵗ CType),swap ($ᵗ CType)]
  conv_rhs => rhs; rw [← expectation_const ($ᵗ Secret k) (peak k a)]
  rw [← expectation_add]
  apply Span.mono_E
  intro s
  refine le_trans ?_ (add_le_add le_rfl
    ((best_exists k a).choose_spec.choose_spec.2 (L s) s (hl s)))
  rw [collisionRate,Fintype.expect_eq_sum_div_card,← SquaredBias.expectation_uniform_eq_sum_div,
    ← expectation_add]
  apply Span.mono_E
  intro C
  unfold collide
  split_ifs <;> grind

theorem fixed_guess {Y : Type} [Fintype Y] (c : Secret k → Y) (g : Y → Secret k) :
    (expectation ($ᵗ Secret k) fun s ↦ if g (c s) = s then (1:ℝ) else 0) ≤
      Fintype.card Y / (2:ℝ)^N := by
  have h : (Finset.univ.filter fun s ↦ g (c s) = s) ⊆ Finset.univ.image g := by
    intro s hs
    exact Finset.mem_image.mpr ⟨c s,Finset.mem_univ _,(Finset.mem_filter.mp hs).2⟩
  have hc := (Finset.card_le_card h).trans Finset.card_image_le
  rw [Finset.card_univ] at hc
  have hn : Fintype.card (Secret k) = 2^N := by simp [Secret]
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Finset.sum_filter,Finset.sum_const,
    nsmul_eq_mul,mul_one,hn,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective

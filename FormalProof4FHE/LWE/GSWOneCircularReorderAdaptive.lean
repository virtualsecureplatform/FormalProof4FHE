import FormalProof4FHE.LWE.GSWOneCircularReorderGrowing
import FormalProof4FHE.LWE.GSWOneCircularSketchTree

/-! # Exact cancellation against adaptive observations of the message bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators RealInnerProductSpace
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
open Prediction Summary

variable {n d r : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "P" => Equiv.Perm (Fin d)
local notation "V" => EuclideanSpace ℝ P


variable {m : ℕ} (s : Bits n) (v : EuclideanSpace ℝ (Equiv.Perm (Fin d)))

theorem cancel_function (hm : m ≤ r) (idx : Fin m → Fin n) (f : Bits m → ℝ) :
    ∑ π : P, f (move e π s ∘ idx) * missing (localSpace e r s) v π = 0 := by
  have he (π : P) : f (move e π s ∘ idx) * missing (localSpace e r s) v π =
      ∑ b : Bits m, f b * (if move e π s ∘ idx = b then missing (localSpace e r s) v π else 0) := by
    simp
  simp_rw [he]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ ↦ by rw [← Finset.mul_sum,cancel_at_most e hm, mul_zero]

variable {C : Type} [Fintype C] (coins : ProbComp C)
  (T : C → Sketch.Tree (Fin n) Bool m)

noncomputable def value (y : Bits n) :=
  Sketch.accept (coins >>= fun c ↦ Sketch.Tree.run y (T c))

theorem cancel_adaptive (hm : m ≤ r) :
    ∑ π : P, value coins T (move e π s) * missing (localSpace e r s) v π = 0 := by
  simp only [value,Sketch.Tree.random_replay,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun idx _ ↦ ?_
  exact cancel_function e s v hm idx (fun b ↦
    Sketch.accept (coins >>= fun c ↦ Sketch.Tree.replay (T c) idx b))

theorem adaptive_mem (hm : m ≤ r) :
    (WithLp.toLp 2 (fun π ↦ value coins T (move e π s)) : V) ∈ localSpace e r s := by
  let U := localSpace e r s
  let x : V := WithLp.toLp 2 (fun π ↦ value coins T (move e π s))
  have hx : ⟪x - project U x, x⟫ = (0:ℝ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
    simp only [Pi.star_apply,star_trivial]
    exact cancel_adaptive e s x coins T hm
  have hp : ⟪x - project U x, project U x⟫ = (0:ℝ) := by
    rw [inner_sub_left]
    have ht : ⟪project U x, project U x⟫ = ⟪x, project U x⟫ :=
      U.inner_orthogonalProjectionOnto_eq_of_mem_right (U.orthogonalProjectionOnto x) x
    rw [ht,sub_self]
  have he : x = project U x := by
    apply sub_eq_zero.mp
    apply inner_self_eq_zero (𝕜 := ℝ) |>.mp
    rw [inner_sub_right,hx,hp,sub_self]
  change x ∈ U
  rw [he]
  exact (U.orthogonalProjectionOnto x).property

theorem monotone (hm : m ≤ r) : localSpace e m s ≤ localSpace e r s := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  let b : Pattern n r := fun i ↦ if hi : i.val < m then a ⟨i.val,hi⟩ else none
  have he (y : Bits n) : agrees b y ↔ agrees a y := by
    constructor
    · intro h i
      simpa [b,i.isLt] using h (i.castLE hm)
    · intro h i
      by_cases hi : i.val < m
      · simpa [b,hi] using h ⟨i.val,hi⟩
      · simp [b,hi]
  have hx : indicator e s a = indicator e s b := by
    ext π
    simp [indicator,he]
  rw [hx]
  exact Submodule.subset_span (Set.mem_range_self _)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

private theorem project_mem {I : Type} [Fintype I]
    (U : Submodule ℝ (EuclideanSpace ℝ I)) (x : EuclideanSpace ℝ I) (hx : x ∈ U) :
    project U x = x :=
  congrArg Subtype.val (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (⟨x,hx⟩ : U))

theorem of_local {b : ℕ → ℕ} (h : ∀ k, b k ≤ dimension k) (D : ∀ k, ViewObserver k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) (t : ℕ)
    (hl : ∀ᶠ k in Filter.atTop, ∀ s ρ,
      row (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) s ρ ∈
        localSpace (Prefix.splitAt (h k)) t s) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_high h D hc]
  refine negligible_of_eventuallyLE ?_ negligible_zero
  filter_upwards [hl,(growing h D hc).eventually (Filter.eventually_ge_atTop t)] with k hk ht
  let U := localSpace (Prefix.splitAt (h k)) (cutoff h D k)
  let X := row (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))
  have he (s ρ) : project (U s) (X s ρ) = X s ρ :=
    project_mem (U s) (X s ρ) (monotone (Prefix.splitAt (h k)) s ht (hk s ρ))
  have hz : high h D k = 0 := by
    change (𝔼 s, 𝔼 ρ, missing (U s) (X s ρ) ρ) = 0
    simp only [missing,he,sub_self,Finset.expect_const Finset.univ_nonempty]
  simp [hz]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal

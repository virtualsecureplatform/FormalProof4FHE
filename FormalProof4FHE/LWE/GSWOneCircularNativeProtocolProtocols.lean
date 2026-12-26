import FormalProof4FHE.LWE.GSWOneCircularNativeProtocolScore

/-! # Low rank after fixing public coins -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open HelperEntropy

open NativeHints

open NativeAux

open NativeSpan (fluctuation processed profile discrepancy Factored)
open Extrapolate (score)
variable {X Y U V : Type} [Fintype Y] [Fintype V]

theorem factor_rank {I : Type} [Fintype I] (B : X → Y → ℝ)
    (a : X → I → ℝ) (b : I → Y → ℝ) (h : ∀ x y, B x y = ∑ i, a x i * b i y) :
    (Matrix.of B).rank ≤ Fintype.card I := by
  have he : Matrix.of B = Matrix.of a * Matrix.of b := by
    ext x y
    exact h x y
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)

theorem protocol_rank {l : ℕ} {B : X → Y → ℝ} (h : Mask.Protocol l B) :
    (Matrix.of B).rank ≤ l := by
  obtain ⟨a,b,he⟩ := h.expand
  exact (factor_rank B a b he).trans_eq (Fintype.card_fin _)

theorem pull_rank [Fintype X] (B : X → Y → ℝ) (u : U → X) (v : V → Y) :
    (Matrix.of (fun x y ↦ B (u x) (v y))).rank ≤ (Matrix.of B).rank := by
  let L := Matrix.of (fun i j ↦ if u i = j then (1:ℝ) else 0)
  let R := Matrix.of (fun i j ↦ if v j = i then (1:ℝ) else 0)
  have he : Matrix.of (fun x y ↦ B (u x) (v y)) = (L * Matrix.of B) * R := by
    ext x y
    simp [L,R,Matrix.mul_apply,ite_mul,mul_ite]
  rw [he]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

omit [Fintype Y] [Fintype V] in
theorem pull_protocol {l : ℕ} {B : X → Y → ℝ} (h : Mask.Protocol l B)
    (u : U → X) (v : V → Y) : Mask.Protocol l (fun x y ↦ B (u x) (v y)) := by
  induction h with
  | leaf a b => exact .leaf (a ∘ u) (b ∘ v)
  | left c _ _ ih jh => exact .left (c ∘ u) ih jh
  | right c _ _ ih jh => exact .right (c ∘ v) ih jh

/-- A separate bounded table for each fixing of the shared randomness.
The communication condition is imposed on the approximant, and the actual
test is the circuit required by the security theorem. -/
def Approx (f : X → Y → ℝ) (L : ℕ) (η : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (B : I → X → Y → ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧
    (∀ i, (Matrix.of (B i)).rank ≤ L) ∧ (∀ i x y, |B i x y| ≤ 1) ∧
    ∀ x y, |f x y - ∑ i, p i * B i x y| ≤ η

theorem pull_approx [Fintype X] {f : X → Y → ℝ} {L : ℕ} {η : ℝ} (h : Approx f L η)
    (u : U → X) (v : V → Y) : Approx (fun x y ↦ f (u x) (v y)) L η := by
  obtain ⟨I,hI,p,B,hp,ht,hr,hu,he⟩ := h
  exact ⟨I,hI,p,fun i x y ↦ B i (u x) (v y),hp,ht,
    fun i ↦ (pull_rank (B i) u v).trans (hr i),fun i x y ↦ hu i (u x) (v y),
    fun x y ↦ he (u x) (v y)⟩

theorem rank_approx {f : X → Y → ℝ} {L : ℕ} (h : (Matrix.of f).rank ≤ L)
    (hu : ∀ x y, |f x y| ≤ 1) : Approx f L 0 :=
  ⟨Unit,inferInstance,fun _ ↦ 1,fun _ ↦ f,fun _ ↦ zero_le_one,by simp,
    fun _ ↦ h,fun _ ↦ hu,fun _ _ ↦ by simp⟩

theorem protocol_approx {f : X → Y → ℝ} {L : ℕ} {η : ℝ} {I : Type} [Fintype I]
    (p : I → ℝ) (B : I → X → Y → ℝ) (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1)
    (hr : ∀ i, ∃ l ≤ L, Mask.Protocol l (B i)) (hu : ∀ i x y, |B i x y| ≤ 1)
    (he : ∀ x y, |f x y - ∑ i, p i * B i x y| ≤ η) : Approx f L η := by
  refine ⟨I,inferInstance,p,B,hp,ht,?_,hu,he⟩
  intro i
  obtain ⟨_,hl,h⟩ := hr i
  exact (protocol_rank h).trans hl

end FormalProof4FHE.LWE.GSWOneCircular.NativeProtocol

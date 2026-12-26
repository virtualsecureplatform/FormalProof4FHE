import FormalProof4FHE.LWE.GSWOneCircularNativeCubeDual

/-! # Adaptive decisions from polynomial queries over the binary field -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeCube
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

open Parity (walsh flipBy)
variable {n r : ℕ}
local notation "Fn" => Bits n → ℝ

section

local notation "Pred" => Bits n → Bool

/-- Sums of products of at most r coordinates over the binary field. -/
inductive Degree {n : ℕ} : ℕ → (Bits n → Bool) → Prop
  | constant (r : ℕ) (b : Bool) : Degree r (fun _ ↦ b)
  | add {r : ℕ} {f g : Bits n → Bool} (hf : Degree r f) (hg : Degree r g) :
      Degree r (fun s ↦ f s ^^ g s)
  | mul {r : ℕ} (i : Fin n) {f : Bits n → Bool} (hf : Degree r f) :
      Degree (r+1) (fun s ↦ s i && f s)

def diff (u : Bits n) (f : Pred) := fun s ↦ f s ^^ f (Parity.combine u s)

theorem raise_degree {f : Pred} (h : Degree r f) : Degree (r+1) f := by
  induction h with
  | constant => exact .constant _ _
  | add _ _ hf hg => exact .add hf hg
  | mul i _ hf => exact .mul i hf

theorem shift_degree {f : Pred} (h : Degree r f) (u : Bits n) :
    Degree r (fun s ↦ f (Parity.combine u s)) := by
  induction h with
  | constant => exact .constant _ _
  | add _ _ hf hg => exact .add hf hg
  | @mul r i f _ hf =>
    cases he : u i
    · simp only [Parity.combine,he,Bool.false_xor]
      exact .mul i hf
    · have hi (s : Bits n) : (Parity.combine u s i && f (Parity.combine u s)) =
          ((s i && f (Parity.combine u s)) ^^ f (Parity.combine u s)) := by
        rw [show Parity.combine u s i = !s i by simp [Parity.combine,he]]
        cases s i <;> cases f (Parity.combine u s) <;> rfl
      simp_rw [hi]
      exact .add (.mul i hf) (raise_degree hf)

theorem zero_diff {f : Pred} (h : Degree 0 f) (u : Bits n) (s : Bits n) : diff u f s = false := by
  have he : ∀ d, ∀ g : Bits n → Bool, Degree d g → d = 0 → g s = g (Parity.combine u s) := by
    intro d g hg
    induction hg with
    | constant => exact fun _ ↦ rfl
    | add _ _ ih jh => intro h; exact congrArg₂ Bool.xor (ih h) (jh h)
    | mul => simp
  simp [diff,he 0 f h rfl]

theorem lower_degree {f : Pred} (h : Degree r f) (u : Bits n) :
    Degree (r-1) (diff u f) := by
  induction h with
  | constant r b => exact .constant _ _
  | @add r f g _ _ hf hg =>
    convert Degree.add hf hg using 1
    funext s
    unfold diff
    simp [Bool.xor_left_comm,Bool.xor_comm]
  | @mul r i f h hf =>
    have he : diff u (fun s ↦ s i && f s) =
        fun s ↦ (s i && diff u f s) ^^ (u i && f (Parity.combine u s)) := by
      funext s
      change ((s i && f s) ^^ ((u i ^^ s i) && f (Parity.combine u s))) =
        ((s i && (f s ^^ f (Parity.combine u s))) ^^ (u i && f (Parity.combine u s)))
      cases s i <;> cases u i <;> cases f s <;> cases f (Parity.combine u s) <;> rfl
    rw [he, Nat.add_sub_cancel]
    apply Degree.add
    · cases r with
      | zero =>
        simp only [zero_diff h,Bool.and_false]
        exact .constant _ _
      | succ r => exact .mul i hf
    · cases he : u i
      · simp only [Bool.false_and]
        exact .constant _ _
      · simp only [Bool.true_and]
        exact shift_degree h u

def signOf (f : Pred) (s : Bits n) : ℝ := if f s then -1 else 1

theorem difference_sign (u : Bits n) (f : Pred) :
    derivative u (signOf f) = signOf (diff u f) := by
  funext s
  unfold derivative signOf diff
  cases f s <;> cases f (Parity.combine u s) <;> norm_num

theorem degree_phase {f : Pred} (h : Degree r f) : Phase r (signOf f) := by
  induction r generalizing f with
  | zero =>
    intro A s
    obtain ⟨⟨u,B⟩,rfl⟩ := adjoin.surjective A
    rw [cube_succ,cube_zero,difference_sign,signOf,zero_diff h]
    rfl
  | succ r ih =>
    intro A s
    obtain ⟨⟨u,B⟩,rfl⟩ := adjoin.surjective A
    rw [cube_succ,difference_sign]
    exact ih (lower_degree h u) B s

theorem degree_bit (i : Fin n) : Degree 1 (fun s : Bits n ↦ s i) := by
  simpa only [Bool.and_true] using Degree.mul i (Degree.constant 0 true)

theorem degree_pair (i j : Fin n) : Degree 2 (fun s : Bits n ↦ s i && s j) :=
  Degree.mul i (degree_bit j)

theorem product_sign {I : Type} (L : Finset I) (g : I → Bool) :
    (∏ i ∈ L, Parity.bitSign (g i)) = 1 ∨ (∏ i ∈ L, Parity.bitSign (g i)) = -1 := by
  induction L using Finset.induction_on with
  | empty => simp
  | @insert i L hi ih =>
    rw [Finset.prod_insert hi]
    rcases ih with h|h <;> rw [h] <;> cases g i <;> norm_num [Parity.bitSign]

theorem degree_sum {I : Type} (L : Finset I) {g : I → Bits n → Bool}
    (hg : ∀ i, Degree r (g i)) :
    Degree r (fun s ↦ decide (∏ i ∈ L, Parity.bitSign (g i s) = -1)) := by
  induction L using Finset.induction_on with
  | empty =>
    norm_num
    exact .constant _ _
  | @insert i L hi ih =>
    convert Degree.add (hg i) ih using 1
    funext s
    rw [Finset.prod_insert hi]
    rcases product_sign L (fun j ↦ g j s) with h|h <;> rw [h] <;>
      cases g i s <;> norm_num [Parity.bitSign]

def quadratic (S : Finset (Fin n × Fin n)) (s : Bits n) :=
  decide ((∏ ij ∈ S, Parity.bitSign (s ij.1 && s ij.2)) = -1)

theorem degree_quadratic (S : Finset (Fin n × Fin n)) :
    Degree 2 (quadratic S) :=
  degree_sum S (g := fun ij s ↦ s ij.1 && s ij.2) fun _ ↦ degree_pair _ _

end

/-! ## Adaptive decisions from polynomial queries on all hidden bits -/

section

open BoundedMoment

theorem gate_bound {J : Fn} {B : ℝ} (h : Dual r B J)
    {p : Bits n → Bool} (hp : Degree r p) (b : Bool) :
    Dual r B (fun s ↦ if p s = b then J s else 0) := by
  let c : ℝ := if b then -1 else 1
  have he : (fun s ↦ if p s = b then J s else (0:ℝ)) =
      fun s ↦ (1/2:ℝ) * (J s + c * (signOf p s * J s)) := by
    funext s
    cases h : p s <;> cases b <;> norm_num [c,signOf,h] <;> ring
  rw [he]
  have hd := dual_scale (dual_add h (dual_scale (dual_product h (degree_phase hp)) c)) (1/2)
  have hc : |c| = 1 := by unfold c; split <;> norm_num
  exact dual_mono hd (by rw [hc]; norm_num; linarith)

/-- The query polynomial at each node can depend on the entire previous path. -/
inductive Tree {n : ℕ} (r : ℕ) : ℕ → (Bits n → ℝ) → Prop
  | leaf (b : ℕ) (a : ℝ) (ha : |a| ≤ 1) : Tree r b (fun _ ↦ a)
  | query {b : ℕ} {p : Bits n → Bool} (hp : Degree r p) {f g : Bits n → ℝ}
      (hf : Tree r b f) (hg : Tree r b g) :
      Tree r (b+1) (fun s ↦ if p s then f s else g s)
  | random {b : ℕ} {I : Type} [Fintype I] (μ : ProbComp I)
      (f : I → Bits n → ℝ) (hf : ∀ i, Tree r b (f i)) :
      Tree r b (fun s ↦ expectation μ (fun i ↦ f i s))

theorem tree_dual {b : ℕ} {f : Fn} (h : Tree r b f) : Dual r (2^b) f := by
  induction h with
  | leaf b a ha => exact dual_mono (dual_constant ha) (one_le_pow₀ (by norm_num))
  | @query b p hp f g _ _ hf hg =>
    have he : (fun s ↦ if p s then f s else g s) = fun s ↦
        (if p s = true then f s else 0) + (if p s = false then g s else 0) := by
      funext s
      cases p s <;> simp
    rw [he,pow_succ,mul_two]
    exact dual_add (gate_bound hf hp true) (gate_bound hg hp false)
  | random μ f _ ih => exact dual_blend μ ih

theorem quadratic_query {b : ℕ} (S : Finset (Fin n × Fin n))
    {f g : Fn} (hf : Tree 2 b f) (hg : Tree 2 b g) :
    Tree 2 (b+1) (fun s ↦ if quadratic S s then f s else g s) :=
  .query (degree_quadratic S) hf hg

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeCube

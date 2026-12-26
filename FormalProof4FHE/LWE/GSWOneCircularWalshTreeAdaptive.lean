import FormalProof4FHE.LWE.GSWOneCircularWalshTreePath

/-! # Adaptive parity decisions and terminal parity lists -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshTree

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open WalshProduct

open OracleComp BoundedMoment
open scoped FormalProof4FHE ENNReal

/-! ## Combining adaptive branches without a factor for the number of paths -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q
variable {G : Type} [AddCommGroup G] [Fintype G]
local notation "Dual" => AddChar G ℂ
local notation "Rows" => Fin n → G
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}
open LeftoverHash (binarySubsetSum)

variable {Q : Type} [Fintype Q]

noncomputable def selectWeight (W : Fn) (v : K → Q) (i : Q) : Fn :=
  fun s ↦ if v s = i then W s else 0

omit [Fintype Q] in
theorem Fixed.split {C E : Coords} {L : Map} {M : K → Bits m}
    {W : Fn} (hw : Fixed C L W) {v : K → Q} (hv : Fixed E M v) (i : Q) :
    Fixed (C ∪ E) (stack L M) (selectWeight W v i) := by
  intro u hu hl s
  obtain ⟨ha,hb⟩ := (stack_eq ..).mp hl
  have he := hw _ (fun j h ↦ hu j (Finset.mem_union_left _ h)) ha s
  have he' := hv _ (fun j h ↦ hu j (Finset.mem_union_right _ h)) hb s
  simp only [selectWeight,he,he']

theorem sum_mass (W : Fn) (v : K → Q) : (∑ i, mass (selectWeight W v i)) = mass W := by
  simp only [mass,← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (v s)]
  · simp [selectWeight]
  · intro j _ hj
    simp [selectWeight,Ne.symm hj]
  simp

omit [Fintype G] in
theorem branch (χ : Dual) (T : Rows) (W : Fn) (v : K → Q) (f : Q → Fn)
    (h : ∀ i, ‖signal χ T (selectWeight W v i * f i)‖ ≤ mass (selectWeight W v i) * B) :
    ‖signal χ T (W * fun s ↦ f (v s) s)‖ ≤ mass W * B := by
  have he : signal χ T (W * fun s ↦ f (v s) s) =
      ∑ i, signal χ T (selectWeight W v i * f i) := by
    simp only [signal,← Finset.expect_sum_comm]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (v s)]
    · simp [selectWeight]
    · intro j _ hj
      simp [selectWeight,Ne.symm hj]
    simp
  rw [he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h i).trans_eq ?_)
  rw [← Finset.sum_mul,sum_mass]

omit [Fintype G] in
theorem random (χ : Dual) (T : Rows) (W : Fn) (μ : ProbComp Q) (f : Q → Fn)
    (h : ∀ i, ‖signal χ T (W * f i)‖ ≤ B) :
    ‖signal χ T (W * fun s ↦ expectation μ (fun i ↦ f i s))‖ ≤ B := by
  have he : signal χ T (W * fun s ↦ expectation μ (fun i ↦ f i s)) =
      ∑ i, (Pr[= i | μ].toReal : ℂ) * signal χ T (W * f i) := by
    simp only [signal,Pi.mul_apply,expectation,Complex.ofReal_mul,Complex.ofReal_sum,
      Finset.mul_sum,Finset.sum_mul,Finset.mul_expect,Finset.expect_sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.expect_congr rfl fun s _ ↦ ?_
    ring
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans ?_ (expectation_const μ B).le)
  unfold expectation
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

end

/-! ## Adaptive parity and coordinate queries with a final batch -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)
local notation "Map" => Bits n → Bits q
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {χ : AddChar G ℂ} {T : Fin n → G} {B : ℝ}
open LeftoverHash (binarySubsetSum)

/-- A path can alternate arbitrary coordinate and parity batches.
A coordinate costs one, a parity costs two, and the final batch
of parities costs one per answer. Randomization is free. -/
inductive Tree {n : ℕ} : ℕ → (Bits n → ℝ) → Prop
  | last {b m : ℕ} {L : Bits n → Bits m} {f : Bits n → ℝ} (hl : Stable L)
      (hm : m ≤ b) (hf : ∀ s, |f s| ≤ 1) (he : ∀ u v, L u = L v → f u = f v) :
      Tree b f
  | next {b a m : ℕ} {Q : Type} [Fintype Q] {E : Finset (Fin n)} {L : Bits n → Bits m}
      {v : Bits n → Q} {f : Q → Bits n → ℝ} (hl : Stable L) (hv : Fixed E L v)
      (ha : E.card + 2*m + a ≤ b) (hf : ∀ i, Tree a (f i)) :
      Tree b (fun s ↦ f (v s) s)
  | coin {b : ℕ} {Q : Type} [Fintype Q] (μ : ProbComp Q) (f : Q → Bits n → ℝ)
      (hf : ∀ i, Tree b (f i)) : Tree b (fun s ↦ expectation μ (fun i ↦ f i s))

variable {b : ℕ}

theorem Tree.path {f : Fn} (h : Tree b f) (hb : Bound χ T r B)
    {C : Coords} {L : Map} {W : Fn} (hw : Fixed C L W) (hl : Stable L)
    (hq : C.card + 2*q + b + r ≤ n) :
    ‖signal χ T (W*f)‖ ≤ mass W * (B+B) := by
  induction h generalizing q C W with
  | last hm ha hf he => exact hb.weighted hw hl hm (by omega) _ hf he
  | @next b a m Q hQ E M v f hm hv ha hf ih =>
    refine branch χ T W v f (fun i ↦ ih i (hw.split hv i) (hl.stack hm) ?_)
    have := Finset.card_union_le C E
    omega
  | coin μ f _ ih => exact random χ T W μ f (fun i ↦ ih i hw hl hq)

def noneRead (n : ℕ) : Bits n → Bits 0 := fun _ ↦ emptyBits

theorem stable_empty (n : ℕ) : Stable (noneRead n) := fun _ _ _ _ ↦ rfl

theorem Tree.bound {f : Fn} (h : Tree b f) (hb : Bound χ T r B) (hq : b + r ≤ n) :
    ‖signal χ T f‖ ≤ B+B := by
  have hw : Fixed ∅ (noneRead n) (1 : Fn) := fun _ _ _ _ ↦ rfl
  simpa [mass] using h.path hb hw (stable_empty n) (by simpa)

theorem Tree.translate {f : Fn} (h : Tree b f) (u : K) :
    Tree b (fun s ↦ f (combine s u)) := by
  induction h with
  | last hl ha hf he => exact .last hl ha (fun _ ↦ hf _) fun _ _ hx ↦ he _ _ (hl _ _ hx _)
  | @next b a m Q hQ E M v f hm hv ha hf ih =>
    apply Tree.next (v := fun s ↦ v (combine s u)) (f := fun i s ↦ f i (combine s u))
      hm _ ha ih
    intro z hz he s
    change v (combine (combine z s) u) = _
    rw [show combine (combine z s) u = combine z (combine s u) from funext fun i ↦ by
      simp [combine]]
    exact hv z hz he _
  | coin μ f _ ih => exact .coin μ (fun i s ↦ f i (combine s u)) ih

end

/-! ## Converting ordinary parity decision trees -/

section

variable {n q m r t : ℕ}
local notation "K" => Bits n
local notation "Coords" => Finset (Fin n)

variable {b : ℕ} {f g : Bits n → ℝ}

theorem of_reads (h : Reads m f) (hf : ∀ s, |f s| ≤ 1) (hm : m ≤ b) : Tree b f := by
  obtain ⟨Z,hz⟩ := h
  exact .last (answers_stable Z) hm hf (fun x y he ↦ hz x y (answers_eq _ he))

theorem coordinate (i : Fin n) (hf : Tree b f) (hg : Tree b g) :
    Tree (b+1) (fun s ↦ if s i then f s else g s) := by
  refine Tree.next (a := b) (E := {i}) (v := fun s ↦ s i) (f := fun (j : Bool) s ↦ if j then f s else g s)
    (stable_empty n) ?_ (by simp [add_comm]) ?_
  · intro z hz _ s
    simp [combine,hz i (by simp)]
  intro j
  cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> assumption

theorem parity (z : K) (hf : Tree b f) (hg : Tree b g) :
    Tree (b+2) (fun s ↦ if walsh z s = 1 then f s else g s) := by
  let Z : Fin 1 → K := fun _ ↦ z
  let v := fun s ↦ answers Z s 0
  have hv : Fixed ∅ (answers Z) v :=
    fun _ _ he s ↦ congrFun ((answers_stable Z).shift he s) 0
  have hh : ∀ j : Bool, Tree b (fun s ↦ if j then f s else g s) := by
    intro j
    cases j <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> assumption
  simpa [v,Z,answers] using Tree.next
    (answers_stable Z) hv (show (∅ : Coords).card + 2*1 + b ≤ b+2 by simp [add_comm]) hh

theorem adaptive (h : NativeBias.ParityTree b f) : Tree (2*b) f := by
  induction h with
  | leaf b a ha => exact .last (stable_empty n) (Nat.zero_le _) (fun _ ↦ ha) (fun _ _ _ ↦ rfl)
  | query z _ _ hf hg =>
    rw [Nat.mul_succ]
    exact parity z hf hg
  | random μ f _ ih => exact .coin μ f ih

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshTree

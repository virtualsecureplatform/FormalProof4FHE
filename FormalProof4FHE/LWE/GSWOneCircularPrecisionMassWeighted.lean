import FormalProof4FHE.LWE.GSWOneCircularPrecisionBudgetBatch

/-! # Averaging masked observations with individual weights -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PrecisionMass
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open NativePublic (run bump)
open NativeHalf (after applyStep)
open NativeBias (uniform_average iid_average)

open MaskPrecision (OddShift smooth smooth_add smooth_bound changeRows phase erase Free)
open NativeParity (accept)
open Extrapolate (score)

/-! ## Averaging with an envelope preserved by the hidden mask bits -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Rows" => Finset (Fin n)

local notation "Fn" => Matrix (Fin n) (Fin m) (ZMod q) → ℕ → ℝ
local notation "Weight" => Matrix (Fin n) (Fin m) (ZMod q) → ℝ

theorem weighted_decay {T k m : ℕ} (ht : 0 < T) {f : ℕ → ℝ} {B : ℝ} (ho : OddShift T f)
    (h : ∀ x, |f x| ≤ B) (hm : k * (4*T^2) ≤ m) (x : ℕ) :
    |smooth m f x| ≤ B*(1/2:ℝ)^k := by
  induction k generalizing m x with
  | zero => rw [pow_zero,mul_one]; exact smooth_bound h m x
  | succ k ih =>
    rw [Nat.succ_mul] at hm
    obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 4*T^2 ≤ m by omega)
    rw [hr,smooth_add,pow_succ _ k,← mul_assoc,mul_one_div]
    exact MaskPrecision.halve ht (ho.smooth _) (ih (m := r) (by omega)) x

theorem weighted_mean (hq : q = 2^w) {j : Pos} {a T : ℕ} (ha : a < w)
    (S : Rows) (G : Fn) (W : Weight) (hg : ∀ A, OddShift T (G A)) (hb : ∀ A x, |G A x| ≤ W A)
    (hf : ∀ i ∈ S, Free j a i G) (hw : ∀ i ∈ S, ∀ A, W (changeRows j a {i} A) = W A) :
    ∃ f, OddShift T f ∧ (∀ x, |f x| ≤ 𝔼 A, W A) ∧ ∀ x, (𝔼 A, G A x) = smooth S.card f x := by
  induction S using Finset.induction_on generalizing G with
  | empty =>
    refine ⟨fun x ↦ 𝔼 A, G A x,?_,?_,?_⟩
    · intro x
      simp only [fun A ↦ hg A x,Finset.expect_neg_distrib]
    · intro x
      exact (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect (fun A _ ↦ hb A x))
    · simp [smooth]
  | @insert i S hi ih =>
    let H := fun A ↦ G (erase j a i A)
    have hh (r : Fin n) (hr : r ∈ S) : Free j a r H := by
      exact (hf r (Finset.mem_insert_of_mem hr)).erase (by rintro rfl; contradiction)
    have he (A : Mask) : W (erase j a i A) = W A := by
      unfold erase
      split
      · exact hw i (Finset.mem_insert_self _ _) A
      rfl
    obtain ⟨f,ho,hu,heq⟩ := ih H (fun _ ↦ hg _) (fun A x ↦ (hb _ x).trans_eq (he A))
      hh (fun r hr ↦ hw r (Finset.mem_insert_of_mem hr))
    refine ⟨f,ho,hu,fun x ↦ ?_⟩
    rw [(hf i (Finset.mem_insert_self _ _)).mean hq ha,Finset.card_insert_of_notMem hi,
      smooth,← heq,← heq]

theorem weighted_bound (hq : q = 2^w) {j : Pos} {a T k : ℕ} (ha : a < w)
    (ht : 0 < T) (S : Rows) (hs : k*(4*T^2) ≤ S.card)
    (G : Fn) (W : Weight) (hg : ∀ A, OddShift T (G A)) (hb : ∀ A x, |G A x| ≤ W A)
    (hf : ∀ i ∈ S, Free j a i G) (hw : ∀ i ∈ S, ∀ A, W (changeRows j a {i} A) = W A) (x : ℕ) :
    |𝔼 A, G A x| ≤ (𝔼 A, W A)*(1/2:ℝ)^k := by
  obtain ⟨f,ho,hu,he⟩ := weighted_mean hq ha S G W hg hb hf hw
  rw [he]
  exact weighted_decay ht ho hu hs _

end

/-! ## The response mass of one summand -/

section

variable {q w n m : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "K" => Bits n
local notation "Pos" => Fin m
local notation "Mask" => Matrix (Fin n) (Fin m) (ZMod q)
local notation "Body" => Fin m → ZMod q

local notation "Term" => BatchTranscript (ZMod q) n m → ℝ

def Reads (j : Pos) (V : Finset (Fin w × Fin n)) (g : Term) : Prop :=
  ∀ X Y, X.2 = Y.2 → (∀ i c, c ≠ j → X.1 i c = Y.1 i c) →
    (∀ a i, (a,i) ∈ V → (X.1 i j).val.testBit a.val = (Y.1 i j).val.testBit a.val) →
    g X = g Y

def Omits (j : Pos) (a : ℕ) (i : Fin n) (g : Term) : Prop :=
  ∀ A y, g (changeRows j a {i} A,y) = g (A,y)

theorem Reads.omits (hq : q = 2^w) {j : Pos} {V : Finset (Fin w × Fin n)} {g : Term}
    (h : Reads j V g) (a : Fin w) (r : Fin n) (hr : (a,r) ∉ V) :
    Omits j a.val r g := by
  intro A y
  refine h _ _ rfl (fun i c hc ↦ MaskPrecision.elsewhere _ _ _ _ (by simp [hc])) ?_
  intro l i hi
  change (changeRows j a.val {r} A i j).val.testBit _ = _
  by_cases hx : i = r
  · subst i
    have hh : a.val ≠ l.val := by
      intro he
      exact hr ((Fin.ext he).symm ▸ hi)
    rw [MaskPrecision.at_row j _ _ A r (by simp),MaskPrecision.flip_bit hq a.isLt]
    simp [hh]
  rw [MaskPrecision.elsewhere _ _ _ _ (by simp [hx])]

/-- Sum a term's absolute values over all possible responses at j. -/
noncomputable def mass (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) :=
  ∑ z : Q, |g (A,Function.update (binaryEmbed s ᵥ* A + v) j z)|

def sample (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) (z : Q) :=
  g (A,binaryEmbed s ᵥ* A + v + Pi.single j z)

theorem le_mass (j : Pos) (s : K) (v : Body) (g : Term) (A : Mask) (z : Q) :
    |sample j s v g A z| ≤ mass j s v g A := by
  have he : binaryEmbed s ᵥ* A + v + Pi.single j z =
      Function.update (binaryEmbed s ᵥ* A + v) j ((binaryEmbed s ᵥ* A + v) j + z) := by
    funext c
    by_cases hc : c = j <;> simp [hc]
  rw [sample,he]
  exact Finset.single_le_sum (f := fun y ↦ |g (A,Function.update (binaryEmbed s ᵥ* A + v) j y)|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)

theorem mass_eq {j : Pos} (s : K) (v : Body) {g : Term} {a : ℕ} {i : Fin n}
    (hg : Omits j a i g) (A : Mask) : mass j s v g (changeRows j a {i} A) = mass j s v g A := by
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [hg A]
  congr 3
  funext c
  by_cases hc : c = j
  · simp [hc]
  simp only [Function.update_of_ne hc,Pi.add_apply,vecMul,changeRows,Matrix.of_apply,hc,
    and_false,ite_false]

end

end FormalProof4FHE.LWE.GSWOneCircular.PrecisionMass

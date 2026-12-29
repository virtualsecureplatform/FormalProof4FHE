import FormalProof4FHE.LWE.GSWOneCircularErrorHintsDisclosure

/-! # Reading errors adaptively after seeing a table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ErrorHints
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open Sketch (accept)

open TaggedExact (Good)

open TaggedExact (table)

/-! ## Adaptive access to the error vector -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Ks" => Bits d
local notation "S" => batch (modulus k) d n (width k)
local notation "ideal" => ($ᵗ BatchTranscript (ZMod (modulus k)) d n)
local notation "price" => FirstMask.price d n (width k)
local notation "Col" => Fin n

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "SetC" => Finset (Fin n)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Observer" => (Fin n → ZMod (modulus k)) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable {a t : ℕ}

/-- Each branch records the probability of accepting along that path.
The bound a pays for all gates along a path, including the decisions
selecting its columns. The initial set is empty. -/
inductive Adaptive (a : ℕ) : SetC → ℕ → (Observer) → Prop
  | stop {T : SetC} {t : ℕ} {F : Observer}
    (hr : Reads T F) (hf : ∀ f, Mixture S (F f) a) : Adaptive a T t F
  | split {T : SetC} {t : ℕ} {F : Observer} (G : Col → Observer)
    (next : ∀ j, Adaptive a (insert j T) t (G j))
    (sum : ∀ f X, accept (F f X) = ∑ j, accept (G j f X)) : Adaptive a T (t+1) F

theorem expect_sum {I X : Type} [Fintype I] [Fintype X] (P : ProbComp X) (G : I → X → ℝ) :
    (expectation P fun x ↦ ∑ i, G i x) = ∑ i, expectation P (G i) := by
  simp only [expectation,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem sum_le {F : Observer} (G : Col → Observer)
    (hs : ∀ f X, accept (F f X) = ∑ j, accept (G j f X)) :
    mean χ Z F ≤ ∑ j, mean χ Z (G j) := by
  have he (s : Ks) : actual χ Z F s = ∑ i, actual χ Z (G i) s := by
    simp only [actual,hs,expect_sum,Finset.expect_sum_comm]
  have hr : random χ F = ∑ i, random χ (G i) := by
    have ht (f : Ys) : score ideal (F f) = ∑ i, score ideal (G i f) := by
      simp only [score,PartialSearch.event]
      change expectation ideal (fun X ↦ accept (F f X)) = _
      simp only [hs,expect_sum]
      rfl
    simp only [random,ht,expect_sum]
  simp only [mean,he,hr,← Finset.sum_sub_distrib,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _

theorem adaptive_bound {δ : ℝ} (hd : 0 ≤ δ) {F : Observer} (hf : Adaptive a T t F)
    (ht : ∀ U : SetC, U.card ≤ T.card + t → Good χ Z U (price+a) δ) :
    mean χ Z F ≤ ((n+1:ℕ):ℝ)^t * δ := by
  induction hf with
  | stop hr hs =>
    exact (bound χ Z _ (ht _ (Nat.le_add_right _ _)) _ hr hs).trans
      (le_mul_of_one_le_left hd (one_le_pow₀ (by simp)))
  | @split T t F G _ h ih =>
    refine (sum_le χ Z G h).trans ?_
    have hh (j : Col) := ih j (fun U hu ↦ ht U (by have := Finset.card_insert_le j T; omega))
    refine (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hh j).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ',mul_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_cast; omega) (by positivity)

end

/-! ## Charging a new request depending on the table and previous answers -/

section

variable {k d n : ℕ}
local notation "Ys" => Fin n → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d n
local notation "Test" => BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool
local notation "S" => batch (modulus k) d n (width k)
local notation "Col" => Fin n

variable (χ : ProbComp (ZMod (modulus k))) (Z : Bits d → Fin n → ZMod (modulus k))
local notation "SetC" => Finset (Fin n)
variable (T : Finset (Fin n)) (c : Fin n)
local notation "Observer" => (Fin n → ZMod (modulus k)) →
  BatchTranscript (ZMod (modulus k)) d n → ProbComp Bool

variable {a t : ℕ}
local notation "Check" => (Fin n → ZMod (modulus k)) →
  BatchTranscript (ZMod (modulus k)) d n → Bool
local notation "Select" => (Fin n → ZMod (modulus k)) →
  BatchTranscript (ZMod (modulus k)) d n → Fin n
variable {b : ℕ}

def guard (p : Check) (F : Observer) : Observer :=
  fun f X ↦ if p f X then F f X else pure false

theorem gate (p : Tr → Bool) (hp : Builds S {p} b)
    (F : Test) (hf : Mixture S F a) :
    Mixture S (fun X ↦ if p X then F X else pure false) (b+a+1) := by
  obtain ⟨I,hI,w,d',hw,ht,hs,he⟩ := hf
  refine ⟨I,hI,w,fun i X ↦ p X && d' i X,hw,ht,fun i ↦ combine hp (hs i) (· && ·),?_⟩
  intro X
  cases hx : p X
  · simp [hx,Sketch.accept]
  simpa only [hx,ite_true,Bool.true_and] using he X

theorem restrict {T : SetC} {F : Observer} (hf : Adaptive a T t F)
    (p : Check) (hp : ∀ f, Builds S {p f} b)
    (hs : ∀ f g : Ys, (∀ j ∈ T, f j = g j) → p f = p g) :
    Adaptive (b+a+1) T t (guard p F) := by
  induction hf with
  | @stop T t F hr ht =>
    refine .stop ?_ (fun f ↦ gate (p f) (hp f) (F f) (ht f))
    intro f g h
    funext X
    simp only [guard,hr f g h,hs f g h]
  | @split T t F G _ ht ih =>
    refine .split (fun j ↦ guard p (G j)) ?_ ?_
    · exact fun j ↦ ih j fun f g h ↦ hs f g fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    intro f X
    cases h : p f X
    · simp [guard,h,Sketch.accept]
    simpa only [guard,h,ite_true] using ht f X

def request (pick : Select) (G : Col → Observer) : Observer := fun f X ↦ G (pick f X) f X

theorem query (pick : Select) (G : Col → Observer)
    (hp : ∀ j f, Builds S {fun X ↦ decide (pick f X = j)} b)
    (hs : ∀ f g : Ys, (∀ j ∈ T, f j = g j) → pick f = pick g)
    (hg : ∀ j, Adaptive a (insert j T) t (G j)) :
    Adaptive (b+a+1) T (t+1) (request pick G) := by
  refine .split (fun j ↦ guard (fun f X ↦ decide (pick f X = j)) (G j)) ?_ ?_
  · exact fun j ↦ restrict (hg j) _ (hp j) fun f g h ↦ by
      rw [hs f g (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]
  intro f X
  rw [Finset.sum_eq_single (pick f X)]
  · simp [request,guard]
  · exact fun j _ hj ↦ by simp [guard,hj.symm,Sketch.accept]
  simp

end

end FormalProof4FHE.LWE.GSWOneCircular.ErrorHints

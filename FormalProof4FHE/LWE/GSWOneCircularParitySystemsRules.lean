import FormalProof4FHE.LWE.GSWOneCircularPairQueriesSecurity

/-! # Dual bounds for simultaneous parity conditions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParitySystems
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeCube (Degree Dual gate_bound dual_mono dual_constant dual_add dual_scale)
open CubeBlock (Fits Within)
open PairQueries (Question Reads adjust)
open PairBalance (test)

/-! ## Gating a dual norm by an entire system of equations -/

section

variable {n r : ℕ} {J : Type} {B A : ℝ}
local notation "free" => Bits n
local notation "answer" => Bits n → ℝ

theorem select {F : answer} (hf : Dual r B F)
    {p : J → free → Bool} (hp : ∀ i, Degree r (p i)) (a : J → Bool) (L : Finset J) :
    Dual r B (fun x ↦ if ∀ i ∈ L, p i x = a i then F x else 0) := by
  induction L using Finset.induction_on with
  | empty => simpa using hf
  | @insert i L _ ih =>
    convert gate_bound ih (hp i) (a i) using 1
    funext x
    simp only [Finset.forall_mem_insert]
    by_cases h : p i x = a i <;> simp [h]

theorem difference {F G : answer} (hf : Dual r B F) (hg : Dual r A G) :
    Dual r (B+A) (fun x ↦ F x - G x) := by
  simpa only [abs_neg,abs_one,one_mul,neg_one_mul,sub_eq_add_neg] using
    dual_add hf (dual_scale hg (-1))

theorem branch {F G : answer} (hf : Dual r B F) (hg : Dual r A G)
    {p : J → free → Bool} (hp : ∀ i, Degree r (p i)) (a : J → Bool) (L : Finset J) :
    Dual r (A+(B+A)) (fun x ↦ if ∀ i ∈ L, p i x = a i then F x else G x) := by
  convert dual_add hg (select (difference hf hg) hp a L) using 1
  funext x
  split <;> abel

end

/-! ## Composing systems of local parity questions -/

section

variable {k n u r b : ℕ}
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k
local notation "offer" => ViewObserver k
local notation "answer" => HelperEntropy.Observation k → ℝ
variable {J : Type} {A B : ℝ}
variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

def Bound (r : ℕ) (B : ℝ) (F : answer) :=
  ∀ X : Obs, Dual r B (fun x ↦ F (adjust e X x))

theorem mono {F : answer} (hf : Bound e r A F) (hab : A ≤ B) : Bound e r B F :=
  fun X ↦ dual_mono (hf X) hab

theorem fixed {F : answer} (h : Reads e ∅ F) (hf : ∀ X, |F X| ≤ B) : Bound e r B F := by
  intro X
  let y : free := fun _ ↦ false
  have he (x) : F (adjust e X x) = F (adjust e X y) :=
    h _ _ (PairQueries.same e ∅ X x y (by simp))
  have ht : Dual r 1 (fun _ : free ↦ (1:ℝ)) := dual_constant (by norm_num)
  have hh := dual_scale ht (F (adjust e X y))
  simp only [mul_one] at hh
  simp only [he]
  exact dual_mono hh (hf _)

theorem choose {g : Obs → J} (hg : Reads e ∅ g) (f : J → answer)
    (hf : ∀ i, Bound e r B (f i)) : Bound e r B (fun X ↦ f (g X) X) := by
  intro X
  have he (x) : g (adjust e X x) = g (adjust e X (fun _ ↦ false)) :=
    hg _ _ (PairQueries.same e ∅ X _ _ (by simp))
  simp only [he]
  exact hf _ X

theorem restrict {F : answer} (hf : Bound e r B F)
    {p : J → Obs → Bool} (hp : ∀ i, Question e r (p i)) (a : J → Bool) (L : Finset J) :
    Bound e r B (fun X ↦ if ∀ i ∈ L, p i X = a i then F X else 0) :=
  fun X ↦ select (hf X) (fun i ↦ PairQueries.question_degree e (hp i) X) a L

theorem check {F G : answer} (hf : Bound e r B F) (hg : Bound e r A G)
    {p : J → Obs → Bool} (hp : ∀ i, Question e r (p i)) (a : J → Bool) (L : Finset J) :
    Bound e r (A+(B+A)) (fun X ↦ if ∀ i ∈ L, p i X = a i then F X else G X) :=
  fun X ↦ branch (hf X) (hg X) (fun i ↦ PairQueries.question_degree e (hp i) X) a L

theorem within {F : offer} (hr : Fits k n r b 0)
    (hf : Bound e r B (test k F)) (hb : B ≤ 2^b) : Within F := by
  refine ⟨n,u,e,r,b,0,hr,CubeProbe.low fun X ↦ ?_⟩
  simp only [CubeBlock.at_view]
  exact mono e hf hb X

end

/-! ## Signed sums of simultaneous parity tests -/

section

variable {k n u r b : ℕ}
local notation "free" => Bits n
local notation "Obs" => HelperEntropy.Observation k

variable {J : Type} {A B : ℝ}
variable (e : Fin n ⊕ Fin u ≃ Fin (dimension k))

theorem aggregate (L : Finset J) (M : J → ℝ) (F : J → free → ℝ)
    (hf : ∀ i, Dual r (M i) (F i)) :
    Dual r (∑ i ∈ L, M i) (fun s ↦ ∑ i ∈ L, F i s) := by
  induction L using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    intro f x _ _
    simp
  | @insert j L hj ih =>
    simp only [Finset.sum_insert hj]
    exact dual_add (hf j) ih

/-- Each summand is supported on the solutions of a separate system.
Only the sum of absolute coefficient values is charged. -/
theorem expansion {T : Type} (L : Finset J) (g : J → Obs → ℝ)
    (hg : ∀ i, Reads e ∅ (g i)) (hm : ∀ X, ∑ i ∈ L, |g i X| ≤ B)
    {p : J → T → Obs → Bool} (hp : ∀ i t, Question e r (p i t))
    (a : J → T → Bool) (S : J → Finset T) :
    Bound e r B (fun X ↦
      ∑ i ∈ L, if ∀ t ∈ S i, p i t X = a i t then g i X else 0) := by
  intro X
  let Y := adjust e X (fun _ ↦ false)
  refine dual_mono (aggregate L (fun i ↦ |g i Y|) (fun i s ↦
    if ∀ t ∈ S i, p i t (adjust e X s) = a i t then g i (adjust e X s) else 0) ?_) (hm Y)
  intro i
  refine select (p := fun t s ↦ p i t (adjust e X s)) (F := fun s ↦ g i (adjust e X s))
    ?_ (fun t ↦ PairQueries.question_degree e (hp i t) X) (a i) (S i)
  have he (s) : g i (adjust e X s) = g i Y :=
    hg i _ _ (PairQueries.same e ∅ X _ _ (by simp))
  simp only [he]
  simpa only [mul_one] using
    dual_scale (dual_constant (r := r) (n := n) (a := 1) (by norm_num)) (g i Y)

end

end FormalProof4FHE.LWE.GSWOneCircular.ParitySystems

import FormalProof4FHE.LWE.GSWOneCircularWordRectangleBounds

/-! # Adaptive communication about one mask word at a time -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WordRectangle

open Finset

/-! ## Composition of word protocols -/

section

variable {X : Type} {n a b : ℕ} {I : Type} [Fintype I] {B : ℝ}
local notation "Tuple" => Fin n → X
local notation "Fn" => (Fin n → X) → ℝ
local notation "Box" => Fin n → X → ℝ

theorem Form.leaf {z : ℝ} (hz : |z| ≤ 1) (hb : |z| ≤ B) :
    Form B (fun _ : Tuple ↦ z) :=
  ⟨Unit,inferInstance,fun _ ↦ z,fun _ _ _ ↦ 1,by simp,by simp,
    by simpa using hb,by intro; simpa using hz,by simp⟩

theorem Form.mono {f : Fn} (h : Form B f) {C : ℝ} (hc : B ≤ C) : Form C f := by
  obtain ⟨J,hJ,c,g,hg,hu,hb,ht,he⟩ := h
  exact ⟨J,hJ,c,g,hg,hu,hb.trans hc,ht,he⟩

theorem Form.map {f : Fn} (h : Form B f) {Y : Type} (p : Fin n → Y → X) :
    Form B (fun x : Fin n → Y ↦ f (fun i ↦ p i (x i))) := by
  obtain ⟨J,hJ,c,g,hg,hu,hb,ht,he⟩ := h
  exact ⟨J,hJ,c,fun j i y ↦ g j i (p i y),fun _ _ _ ↦ hg _ _ _,fun _ _ _ ↦ hu _ _ _,
    hb,fun _ ↦ ht _,fun _ ↦ he _⟩

/-- Joining subtrees charges each branch once, even for repeated visits.
The nonnegative weight may itself be a product of local probabilities. -/
theorem Form.combine (s : I → ℝ) (p : I → Box) (f : I → Fn) (cost : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hp : ∀ i j x, 0 ≤ p i j x) (hu : ∀ i j x, p i j x ≤ 1)
    (ht : ∀ x : Tuple, (∑ i, s i * ∏ j, p i j (x j)) ≤ 1)
    (hb : (∑ i, s i * cost i) ≤ B) (hf : ∀ i, Form (cost i) (f i)) :
    Form B (fun x : Tuple ↦ ∑ i, s i * (∏ j, p i j (x j)) * f i x) := by
  unfold Form at hf
  choose J hJ c g hg hv hc hm he using hf
  let : ∀ i, Fintype (J i) := hJ
  refine ⟨Σ i, J i,inferInstance,fun t ↦ s t.1 * c t.1 t.2,
    fun t j x ↦ p t.1 j x * g t.1 t.2 j x,
    fun _ _ _ ↦ mul_nonneg (hp _ _ _) (hg _ _ _ _),
    fun _ _ _ ↦ (mul_le_of_le_one_right (hp _ _ _) (hv _ _ _ _)).trans (hu _ _ _),?_,?_,?_⟩
  · rw [Fintype.sum_sigma]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hb
    simp only [abs_mul,abs_of_nonneg (hs i),← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hc i) (hs i)
  · intro x
    rw [Fintype.sum_sigma]
    refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) (ht x)
    simp only [abs_mul,abs_of_nonneg (hs i),Finset.prod_mul_distrib,
      mul_mul_mul_comm (s i) _ (∏ j, p i j (x j)),← Finset.mul_sum]
    exact mul_le_of_le_one_right (mul_nonneg (hs i) (prod_nonneg fun _ _ ↦ hp _ _ _)) (hm i x)
  · intro x
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [he i,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [prod_mul_distrib]; ring

end

/-! ## Questions about individual words in any order with repeated visits -/

section

variable {X : Type} {n a b : ℕ} {I : Type} [Fintype I] {B : ℝ}
local notation "Tuple" => Fin n → X
local notation "Fn" => (Fin n → X) → ℝ

theorem Form.ask (j : Fin n) (p : I → X → ℝ) (f : I → Fn) (cost : I → ℝ)
    (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ x, ∑ i, p i x ≤ 1)
    (hc : (∑ i, cost i) ≤ B) (h : ∀ i, Form (cost i) (f i)) :
    Form B (fun x : Tuple ↦ ∑ i, p i (x j) * f i x) := by
  let g (i : I) (k : Fin n) (x : X) := if k = j then p i x else 1
  have he (i : I) (x : Tuple) : (∏ k, g i k (x k)) = p i (x j) :=
    Fintype.prod_ite_eq' j (fun k ↦ p i (x k))
  have hg (i : I) (k : Fin n) (x : X) : 0 ≤ g i k x := by
    unfold g
    split
    · exact hp i x
    exact zero_le_one
  have hu (i : I) (k : Fin n) (x : X) : g i k x ≤ 1 := by
    unfold g
    split
    · exact (single_le_sum (f := fun a ↦ p a x) (fun _ _ ↦ hp _ _) (mem_univ i)).trans (ht x)
    exact le_rfl
  have he' (x : Tuple) : (∑ i, (1:ℝ) * ∏ k, g i k (x k)) ≤ 1 := by
    simp only [one_mul,he]
    exact ht _
  simpa only [one_mul,he] using Form.combine (B := B) (fun _ ↦ 1) g f cost
    (fun _ ↦ zero_le_one) hg hu he' (by simpa only [one_mul] using hc) h

theorem Form.mix (p : I → ℝ) (f : I → Fn)
    (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) (h : ∀ i, Form B (f i)) :
    Form B (fun x : Tuple ↦ ∑ i, p i * f i x) := by
  simpa only [prod_const_one,mul_one] using
    Form.combine (B := B) p (fun _ _ _ ↦ 1) f (fun _ ↦ B) hp
      (by simp) (by simp) (by simp [ht]) (by rw [← Finset.sum_mul,ht,one_mul]) h

/-- Each node queries an arbitrary function of a single word. Its identity,
alphabet and law may depend on all earlier answers. There is no charge for
private random choices, which can include the choice of the next word. -/
inductive Reads (n : ℕ) (X : Type) : ℕ → ((Fin n → X) → ℝ) → Prop where
  | leaf {b : ℕ} {z : ℝ} (hz : |z| ≤ 1) : Reads n X b (fun _ ↦ z)
  | ask {I : Type} [Fintype I] {a b : ℕ} (j : Fin n) (p : I → X → ℝ)
      (f : I → (Fin n → X) → ℝ) (hp : ∀ i x, 0 ≤ p i x) (ht : ∀ x, ∑ i, p i x ≤ 1)
      (hc : Fintype.card I ≤ 2^a) (hf : ∀ i, Reads n X b (f i)) :
      Reads n X (a+b) (fun x ↦ ∑ i, p i (x j) * f i x)
  | mix {I : Type} [Fintype I] {b : ℕ} (p : I → ℝ) (f : I → (Fin n → X) → ℝ)
      (hp : ∀ i, 0 ≤ p i) (ht : (∑ i, p i) = 1) (hf : ∀ i, Reads n X b (f i)) :
      Reads n X b (fun x ↦ ∑ i, p i * f i x)

theorem Reads.form {f : Fn} (h : Reads n X b f) : Form (2^b) f := by
  induction h with
  | leaf hz => exact Form.leaf hz (hz.trans (one_le_pow₀ (by norm_num)))
  | @ask I _ a b j p f hp ht hc _ ih =>
    apply Form.ask j p f (fun _ ↦ 2^b) hp ht _ ih
    rw [sum_const,card_univ,nsmul_eq_mul,pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
  | mix p f hp ht _ ih => exact Form.mix p f hp ht ih

theorem Reads.query (j : Fin n) (p : X → I) (f : I → Fn)
    (hc : Fintype.card I ≤ 2^a) (hf : ∀ i, Reads n X b (f i)) :
    Reads n X (a+b) (fun x ↦ f (p (x j)) x) := by
  simpa only [ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using
    Reads.ask j (fun i y ↦ if p y = i then 1 else 0) f (by intro i x; split <;> norm_num)
      (by simp) hc hf

end

end FormalProof4FHE.LWE.GSWOneCircular.WordRectangle

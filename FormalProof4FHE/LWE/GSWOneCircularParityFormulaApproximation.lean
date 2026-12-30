import FormalProof4FHE.LWE.GSWOneCircularBinaryProbeApproximation

/-! # Binary polynomial approximation of formulas with parity gates -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ParityFormula
open Finset
open MajorityBasis (Degree)
open PolynomialBatch (field)
open PolynomialStored (inputs Exact)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Signals)
open BinaryProbe (norGate err)

/-! ## Parity, NOR and Boolean formula depth -/

section
variable {X : Type} {n r d l : ℕ} {S : Signals X}
local notation "K" => ZMod 2
local notation "Vec" => Fin n → ZMod 2

inductive Gate {n : ℕ} : ((Fin n → K) → K) → Prop
  | allZero : Gate (n := n) norGate
  | parity : Gate (n := n) (fun v ↦ ∑ i, v i)

/-- Maximum fan-in l and depth d. Negation is free. -/
inductive Built (S : Signals X) (l : ℕ) : ℕ → (X → K) → Prop
  | leaf {f : X → Bool} (hf : f ∈ S) : Built S l 0 (field ∘ f)
  | const (c : K) : Built S l 0 (fun _ ↦ c)
  | skip {d : ℕ} {f : X → K} (hf : Built S l d f) : Built S l (d+1) f
  | neg {d : ℕ} {f : X → K} (hf : Built S l d f) : Built S l d (fun x ↦ 1 + f x)
  | join {d n : ℕ} (hn : n ≤ l) {G : (Fin n → K) → K}
      (hg : Gate G) {f : Fin n → X → K} (hf : ∀ i, Built S l d (f i)) :
      Built S l (d+1) (fun x ↦ G (fun i ↦ f i x))

def Formula (S : Signals X) (l d : ℕ) (f : X → Bool) := Built S l d (field ∘ f)

theorem neg {f : X → Bool} (h : Formula S l d f) :
    Formula S l d (fun x ↦ !(f x)) := by
  have he (b : Bool) : field (!b) = 1 + field b := by decide +revert
  simpa only [Formula,Function.comp_def,he] using Built.neg h

theorem or_gate (hn : n ≤ l) {f : Fin n → X → Bool} (h : ∀ i, Formula S l d (f i)) :
    Formula S l (d+1) (fun x ↦ decide (∃ i, f i x = true)) := by
  have hb := Built.neg (Built.join hn .allZero (f := fun i ↦ field ∘ f i) h)
  have he (x : X) : (fun i ↦ field (f i x)) = (0 : Vec) ↔ ¬ ∃ i, f i x = true := by
    simp [funext_iff,PolynomialBatch.field]
  unfold Formula
  convert hb using 1
  funext x
  simp only [Function.comp_apply,norGate,he]
  by_cases hx : ∃ i, f i x = true <;>
    simp [hx,PolynomialBatch.field,show (1:K)+1 = 0 by decide]

theorem and_gate (hn : n ≤ l) {f : Fin n → X → Bool} (h : ∀ i, Formula S l d (f i)) :
    Formula S l (d+1) (fun x ↦ decide (∀ i, f i x = true)) := by
  have hb := neg (or_gate hn (f := fun i x ↦ !(f i x)) fun i ↦ neg (h i))
  convert hb using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp

def readBit (z : K) := decide (z ≠ 0)

theorem read_field (z : K) : field (readBit z) = z := by decide +revert

theorem parity_gate (hn : n ≤ l) {f : Fin n → X → Bool} (h : ∀ i, Formula S l d (f i)) :
    Formula S l (d+1) (fun x ↦ readBit (∑ i, field (f i x))) := by
  simp only [Formula,Function.comp_def,read_field]
  exact Built.join hn .parity (f := fun i ↦ field ∘ f i) h

theorem exact_of_degree {f : X → K} (h : Degree (inputs S) d f) :
    Exact S d (fun x ↦ readBit (f x)) := by
  simpa only [PolynomialStored.Exact,Function.comp_def,read_field] using h

end

/-! ## The cost of approximating a complete gate and all its inputs -/

section
variable {X : Type} {n r d l : ℕ} {S : Signals X}
local notation "K" => ZMod 2
local notation "Vec" => Fin n → ZMod 2
variable [Fintype X] {w : X → ℝ}

noncomputable def fee (l d r : ℕ) : ℝ := ((l:ℝ)+1)^d * (1/2:ℝ)^r

theorem fee_nonneg (l d r : ℕ) : 0 ≤ fee l d r := by unfold fee; positivity

theorem fee_base (l d r : ℕ) : (1/2:ℝ)^r ≤ fee l d r :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))

theorem fee_step (hn : n ≤ l) :
    (n:ℝ)*fee l d r + (1/2:ℝ)^r ≤ fee l (d+1) r := by
  refine (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (fee_nonneg l d r)) (fee_base l d r)).trans ?_
  rw [fee,fee,pow_succ]
  exact le_of_eq (by ring)

theorem fee_mono (l d r : ℕ) : fee l d r ≤ fee l (d+1) r := by
  rw [fee,fee,pow_succ',mul_assoc]
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem one (hw : ∀ x, 0 ≤ w x) (hr : 1 ≤ r)
    {G : (Vec) → K} (hG : Gate G) {P : Fin n → X → K}
    (hp : ∀ i, Degree (inputs S) d (P i)) :
    ∃ Q, Degree (inputs S) (r*d) Q ∧
      err w (fun x ↦ G (fun i ↦ P i x)) Q ≤ (∑ x, w x)*(1/2:ℝ)^r := by
  cases hG with
  | allZero =>
    obtain ⟨U,hU⟩ := BinaryProbe.choose r hw (fun x i ↦ P i x)
    exact ⟨_,BinaryProbe.trial_degree hp U,hU⟩
  | parity =>
    refine ⟨_,.mono (BinaryProbe.sum_degree hp univ) (Nat.le_mul_of_pos_left _ hr),?_⟩
    rw [BinaryProbe.self]
    exact mul_nonneg (sum_nonneg fun x _ ↦ hw x) (by positivity)

theorem layer (hw : ∀ x, 0 ≤ w x) (hr : 1 ≤ r) (hn : n ≤ l)
    {G : (Vec) → K} (hG : Gate G) (f : Fin n → X → K)
    (h : ∀ i, ∃ P, Degree (inputs S) (r^d) P ∧ err w (f i) P ≤ (∑ x, w x)*fee l d r) :
    ∃ Q, Degree (inputs S) (r^(d+1)) Q ∧
      err w (fun x ↦ G (fun i ↦ f i x)) Q ≤ (∑ x, w x)*fee l (d+1) r := by
  choose P hp he using h
  obtain ⟨Q,hQ,hb⟩ := one hw hr hG hp
  rw [pow_succ']
  refine ⟨Q,hQ,(BinaryProbe.trans hw _ _ _).trans (add_le_add
    ((BinaryProbe.one_gate hw G f P).trans (sum_le_sum fun i _ ↦ he i)) hb) |>.trans ?_⟩
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm,← mul_add]
  exact mul_le_mul_of_nonneg_left (fee_step hn) (sum_nonneg fun x _ ↦ hw x)

end

/-! ## Approximating parity formulas under a common pair of input laws -/

section
variable {X : Type} {n r d l : ℕ} {S : Signals X}
local notation "K" => ZMod 2
variable [Fintype X] {w : X → ℝ}

theorem approximate (hw : ∀ x, 0 ≤ w x) (hr : 1 ≤ r)
    {f : X → K} (h : Built S l d f) :
    ∃ P, Degree (inputs S) (r^d) P ∧ err w f P ≤ (∑ x, w x)*fee l d r := by
  have h₀ := sum_nonneg (s := univ) (fun x _ ↦ hw x)
  induction h with
  | @leaf f hf =>
    rw [pow_zero]
    exact ⟨field ∘ f,.var ⟨f,hf,rfl⟩,by rw [BinaryProbe.self]; exact mul_nonneg h₀ (fee_nonneg _ _ _)⟩
  | const c =>
    exact ⟨_,.const _ c,by rw [BinaryProbe.self]; exact mul_nonneg h₀ (fee_nonneg _ _ _)⟩
  | skip _ ih =>
    obtain ⟨P,hp,he⟩ := ih
    rw [pow_succ']
    exact ⟨_,.mono hp (Nat.le_mul_of_pos_left _ hr),
      he.trans (mul_le_mul_of_nonneg_left (fee_mono _ _ _) h₀)⟩
  | neg _ ih =>
    obtain ⟨P,hp,he⟩ := ih
    refine ⟨_,.plus (.const _ 1) hp,?_⟩
    simpa only [BinaryProbe.err,BinaryProbe.miss,add_right_inj] using he
  | join hn hG _ ih => exact layer hw hr hn hG _ ih

theorem boolean (hw : ∀ x, 0 ≤ w x) (hr : 1 ≤ r)
    {f : X → Bool} (h : Formula S l d f) :
    ∃ g, Exact S (r^d) g ∧
      err w (field ∘ f) (field ∘ g) ≤ (∑ x, w x)*fee l d r := by
  obtain ⟨P,hp,he⟩ := approximate hw hr h
  refine ⟨_,exact_of_degree hp,?_⟩
  simpa only [Function.comp_def,read_field] using he

end

end FormalProof4FHE.LWE.GSWOneCircular.ParityFormula

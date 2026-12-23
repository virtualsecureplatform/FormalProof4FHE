import FormalProof4FHE.LWE.GSWOneCircularSwitchPartial
import FormalProof4FHE.LWE.GSWOneCircularSwitchSpectrum

/-! # Selecting interactions between reflected pairs on the original stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph
open Restriction Prediction Extrapolate

variable {n d : ℕ}

structure Check (n d : ℕ) where
  layout : Fin d ⊕ Fin (n-d) ≃ Fin n
  edges : Flags n
  complete : covers (block layout) edges
  target : Bits d

def cut (C : Check n d) (t : Bits d) : Flags n :=
  select Parity.emptyBits C.edges (labels C.layout t)

theorem cut_add (C : Check n d) (s t : Bits d) :
    cut C (Parity.combine s t) = Parity.combine (cut C s) (cut C t) := by
  have he : labels C.layout (Parity.combine s t) =
      Parity.combine (labels C.layout s) (labels C.layout t) := by
    unfold labels
    rw [join_xor,show Parity.combine (Parity.emptyBits : Bits (n-d)) Parity.emptyBits =
      Parity.emptyBits by funext i; rfl]
  funext u
  simp only [cut,he,select,toggle,Parity.combine,Parity.emptyBits]
  cases C.edges u <;> simp [Bool.xor_left_comm]

theorem multiplicative {m : ℕ} (z x y : Bits m) :
    (Parity.walsh z (Parity.combine x y) : ℝ) =
      (Parity.walsh z x : ℝ) * Parity.walsh z y := by
  rw [← Int.cast_mul]
  congr 1
  unfold Parity.walsh
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp only [Parity.combine]
  cases z i <;> cases x i <;> cases y i <;> rfl

def agreesWith (C : Check n d) (z : Flags n) : Prop :=
  ∀ t, Parity.walsh z (cut C t) = Parity.walsh C.target t

instance (C : Check n d) (z : Flags n) : Decidable (agreesWith C z) := by
  unfold agreesWith
  infer_instance

theorem orthogonal (C : Check n d) (z : Flags n) :
    (𝔼 t, (Parity.walsh C.target t : ℝ) * Parity.walsh z (cut C t)) =
      if agreesWith C z then 1 else 0 := by
  split
  next h =>
    have he (t : Bits d) :
        (Parity.walsh C.target t : ℝ) * Parity.walsh z (cut C t) = 1 := by
      rw [h t]
      rcases Parity.unit C.target t with h|h <;> norm_num [h]
    simp [he]
  next h =>
    unfold agreesWith at h
    push Not at h
    obtain ⟨s,hs⟩ := h
    have hn : (Parity.walsh C.target s : ℝ) * Parity.walsh z (cut C s) = -1 := by
      rcases Parity.unit C.target s with h|h <;> rcases Parity.unit z (cut C s) with g|g <;>
        simp [h,g] at hs ⊢
    let f := fun t ↦ (Parity.walsh C.target t : ℝ) * Parity.walsh z (cut C t)
    have he : (𝔼 t, -f t) = 𝔼 t, f t := by
      refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun t ↦ ?_
      change -f t = f (Parity.combine s t)
      simp only [f,cut_add,multiplicative]
      rw [mul_mul_mul_comm,hn,neg_one_mul]
    rw [Finset.expect_neg_distrib] at he
    change (𝔼 t, f t) = 0
    linarith

noncomputable def transform (f : Flags n → ℝ) (a : Flags n) :=
  ∑ z, (Parity.walsh z a : ℝ) * f z

noncomputable def discard (C : Check n d) (f : Flags n → ℝ) (z : Flags n) :=
  if agreesWith C z then 0 else f z

theorem removal (C : Check n d) (f : Flags n → ℝ) (a : Flags n) :
    transform f a - transform (discard C f) a =
      𝔼 t, (Parity.walsh C.target t : ℝ) * transform f (Parity.combine a (cut C t)) := by
  simp only [transform,Finset.mul_sum,Finset.expect_sum_comm,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have he (t : Bits d) :
      (Parity.walsh C.target t : ℝ) * (Parity.walsh z (Parity.combine a (cut C t)) * f z) =
        ((Parity.walsh C.target t : ℝ) * Parity.walsh z (cut C t)) *
          ((Parity.walsh z a : ℝ) * f z) := by rw [multiplicative]; ring
  simp only [he,← Finset.expect_mul,orthogonal,discard]
  split <;> simp

noncomputable def retain (f : Flags n → ℝ) : List (Check n d) → Flags n → ℝ
  | [] => f
  | C :: cs => discard C (retain f cs)

theorem retain_eq (f : Flags n → ℝ) (cs : List (Check n d)) (z : Flags n) :
    retain f cs z = if ∀ C ∈ cs, ¬ agreesWith C z then f z else 0 := by
  induction cs with
  | nil => simp [retain]
  | cons C cs ih =>
    by_cases h : agreesWith C z <;> simp [retain,discard,ih,h]

theorem loss (f : Flags n → ℝ) (cs : List (Check n d)) {b : ℝ}
    (h : ∀ (C : Check n d) (a : Flags n),
      (𝔼 t, |transform f (Parity.combine a (cut C t))|) ≤ b)
    (a : Flags n) :
    |transform f a - transform (retain f cs) a| ≤ ((2:ℝ)^cs.length - 1) * b := by
  induction cs generalizing a with
  | nil => simp [retain]
  | cons C cs ih =>
    rw [retain,List.length_cons,pow_succ]
    refine (abs_sub_le _ (transform (retain f cs) a) _).trans ?_
    rw [removal]
    refine (add_le_add (ih a) ((Finset.abs_expect_le _ _).trans ?_)).trans_eq
      (show ((2:ℝ)^cs.length - 1) * b + (b + (2^cs.length - 1) * b) =
        (2^cs.length * 2 - 1) * b by ring)
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits d))) Finset.univ_nonempty
      ((2^cs.length - 1) * b)]
    refine le_trans ?_ (add_le_add (h C a) le_rfl)
    rw [← Finset.expect_add_distrib]
    refine Finset.expect_le_expect fun t _ ↦ ?_
    have ht : |(Parity.walsh C.target t : ℝ)| = 1 := by
      rcases Parity.unit C.target t with ht|ht <;> simp [ht]
    rw [abs_mul,ht,one_mul]
    exact (sub_le_iff_le_add'.mp ((le_abs_self _).trans
      (abs_abs_sub_abs_le _ _ |>.trans ((abs_sub_comm _ _).le.trans (ih _)))))

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def edgeGap (k : ℕ) (D : ViewObserver k) (a : Flags (dimension k)) :=
  score (real (native k) (dimension k) (publicSamples k) (fresh k))
    (D ∘ publicMap (native k) (publicSamples k) (whole (dimension k)) a) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) D

theorem shifted (k : ℕ) (D : ViewObserver k) (C : Check (dimension k) d)
    (a : Flags (dimension k)) (t : Bits d) :
    transform (coefficient (edgeGap k D)) (Parity.combine a (cut C t)) =
      response a C.edges (native k) (publicSamples k) C.layout (fresh k) D t := by
  have he : Parity.combine a (cut C t) = select a C.edges (labels C.layout t) := by
    funext u
    cases h : C.edges u <;> simp [Parity.combine,cut,select,h,Parity.emptyBits,toggle]
  rw [transform,inversion,he]
  rfl

noncomputable def surviving (k : ℕ) (D : ViewObserver k) (cs : List (Check (dimension k) d)) :=
  ∑ z, retain (coefficient (edgeGap k D)) cs z

theorem approximation {r : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard r)
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (cs : ∀ k, List (Check (dimension k) (r k))) (N : Polynomial ℕ)
    (hn : ∀ k, 2^(cs k).length ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        abs (surviving k (D k) (cs k))|) := by
  obtain ⟨b,hb,h⟩ := Partial.uniform P hl
  refine negligible_of_le ?_ (negligible_polynomial_mul hb N)
  intro k
  have hloss := loss (coefficient (edgeGap k (D k))) (cs k) (b := b k)
    (by
      intro C a
      simp only [shifted]
      exact h k _ (hd k) C.layout a C.edges C.complete) Parity.emptyBits
  have he : transform (coefficient (edgeGap k (D k))) Parity.emptyBits =
      edgeGap k (D k) Parity.emptyBits := inversion _ _
  have ha : |edgeGap k (D k) Parity.emptyBits| =
      advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) := by
    unfold edgeGap Parity.emptyBits
    rw [show publicMap (native k) (publicSamples k) (whole (dimension k)) (fun _ ↦ false) = id
      from funext (Switch.identity _ _ _),Function.comp_id]
    rfl
  rw [he] at hloss
  have hs : ∀ f : Flags (dimension k) → ℝ, transform f Parity.emptyBits = ∑ z, f z := by
    intro f
    simp [transform,Parity.walsh,Parity.emptyBits,Parity.bitSign]
  rw [hs] at hloss
  rw [← ha,← ENNReal.ofReal_natCast]
  refine (ENNReal.ofReal_le_ofReal ((abs_abs_sub_abs_le _ _).trans hloss)).trans ?_
  rw [ENNReal.ofReal_mul (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  exact (sub_le_self _ zero_le_one).trans (by exact_mod_cast hn k)

def singletonLabel (i : Fin d) : Bits d := fun j ↦ decide (j = i)

theorem determined (C : Check n d) (z : Flags n) :
    agreesWith C z ↔ ∀ i, Parity.walsh z (cut C (singletonLabel i)) =
      Parity.walsh C.target (singletonLabel i) := by
  refine ⟨fun h i ↦ h _,fun h t ↦ ?_⟩
  let bits := fun S : Finset (Fin d) ↦ fun i ↦ decide (i ∈ S)
  have he (S : Finset (Fin d)) :
      Parity.walsh z (cut C (bits S)) = Parity.walsh C.target (bits S) := by
    induction S using Finset.induction_on with
    | empty =>
      have hz : cut C (bits ∅) = Parity.emptyBits := by
        have he : labels C.layout (bits ∅) = Parity.emptyBits := by
          funext i
          obtain ⟨v,rfl⟩ := C.layout.surjective i
          cases v <;> simp [labels,join,bits,Parity.emptyBits]
        funext u
        simp [cut,he,select,toggle,Parity.emptyBits]
      rw [hz]
      simp [bits,Parity.walsh,Parity.bitSign,Parity.emptyBits]
    | @insert i S hi ih =>
      have hv : bits (insert i S) = Parity.combine (singletonLabel i) (bits S) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [bits,singletonLabel,Parity.combine,hi]
        · simp [bits,singletonLabel,Parity.combine,hj]
      apply Int.cast_injective (α := ℝ)
      rw [hv,cut_add,multiplicative,multiplicative,h,ih]
  have ht : bits (Finset.univ.filter fun i ↦ t i = true) = t := by
    funext i
    simp [bits]
  exact ht ▸ he (Finset.univ.filter fun i ↦ t i = true)

def internalCheck (e : Fin d ⊕ Fin (n-d) ≃ Fin n) : Check n d where
  layout := e
  edges u := block e (Half.pair u).1 && block e (Half.pair u).2
  complete _ hi hj := by simp [hi,hj]
  target := Parity.emptyBits

theorem survives (f : Flags n → ℝ) (cs : List (Check n d)) (z : Flags n)
    (hz : retain f cs z ≠ 0) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
    (hc : internalCheck e ∈ cs) :
    ∃ i, Parity.walsh z (cut (internalCheck e) (singletonLabel i)) = -1 := by
  rw [retain_eq] at hz
  split at hz
  next h =>
    have hn := h _ hc
    rw [determined] at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,(Parity.unit _ _).resolve_left ?_⟩
    have he : Parity.walsh (internalCheck e).target (singletonLabel i) = 1 := by
      simp [internalCheck,Parity.emptyBits,Parity.walsh,Parity.bitSign]
    exact he ▸ hi
  next => exact (hz rfl).elim

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph

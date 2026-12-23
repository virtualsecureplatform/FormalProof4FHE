import FormalProof4FHE.LWE.GSWOneCircularPairSplit
import FormalProof4FHE.LWE.GSWOneCircularWalsh

/-! # Changing only one direction of an independent cut -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Directed
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit

variable {q n d : ℕ} [NeZero q]
local notation "Edge" => Triangle.Index d

/-- Orient each unordered pair in advance. -/
abbrev Order (d : ℕ) := Triangle.Index d → Bool

def edges (a : Order d) (t : Bits d) (b : Bool) : Finset Edge :=
  Finset.univ.filter fun u ↦ Corner.input t u = (xor (a u) b, !(xor (a u) b))

def smaller (a : Order d) (t : Bits d) : Bool :=
  decide ((edges a t true).card ≤ (edges a t false).card)

def changed (a : Order d) (t : Bits d) := edges a t (smaller a t)

def sides (t : Bits d) (b : Bool) := Finset.univ.filter fun i ↦ t i = b

theorem endpoints (a : Order d) (t : Bits d) (u : Edge)
    (h : u ∈ edges a t true ∪ edges a t false) :
    t (Half.pair u).1 ≠ t (Half.pair u).2 := by
  simp only [Finset.mem_union, edges, Finset.mem_filter, Corner.input, Prod.mk.injEq] at h
  cases ha : a u <;> simp [ha] at h <;> grind

theorem cut_size (a : Order d) (t : Bits d) :
    (edges a t true).card + (edges a t false).card ≤
      (sides t true).card * (sides t false).card := by
  have hd : Disjoint (edges a t true) (edges a t false) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := (Finset.mem_filter.mp hu).2.symm.trans (Finset.mem_filter.mp hv).2
    cases ha : a u <;> simp [ha] at h
  rw [← Finset.card_union_of_disjoint hd, ← Finset.card_product]
  let f : Edge → Fin d × Fin d := fun u ↦
    if t (Half.pair u).1 then Half.pair u else (Half.pair u).swap
  apply Finset.card_le_card_of_injOn f
  · intro u hu
    have he := endpoints a t u hu
    simp [f, sides]
    split <;> simp_all
  · intro u _ v _ h
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
    obtain ⟨l,m,hlm,rfl⟩ := Triangle.covers v
    simp only [f, Half.pair_rank, Prod.swap_prod_mk] at h
    split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> grind

theorem sparse (a : Order d) (t : Bits d) : 8 * (changed a t).card ≤ d^2 := by
  have h := cut_size a t
  have ht : (sides t true).card + (sides t false).card = d := by
    simpa [sides] using Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i ↦ t i = true)
  have he : 2 * (changed a t).card ≤ (sides t true).card * (sides t false).card := by
    unfold changed smaller
    by_cases hx : (edges a t true).card ≤ (edges a t false).card <;> simp [hx] <;> omega
  zify at ht he ⊢
  nlinarith [sq_nonneg (((sides t true).card : ℤ) - (sides t false).card)]

variable (a : Order d) (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Q" => Restriction.internal e g p

def tape (y : Bits d) (b : Bool) : Corner.Tape d := fun u ↦
  (xor (y (Half.pair u).1) (!(xor (a u) b)), xor (y (Half.pair u).2) (xor (a u) b))

def offset (s t : Bits d) : Pivots q d := fun u ↦
  if u ∈ changed a t then Corner.sign (Corner.input s u) else 0

omit [NeZero q] in
theorem align (s y : Bits d) :
    Corner.deviation (Corner.quarter q d) s
      (Corner.shuffle s (tape a y (smaller a (Parity.combine s y)))) =
        offset a s (Parity.combine s y) := by
  funext u
  rw [Corner.quarter_error, offset]
  unfold changed
  generalize smaller a (Parity.combine s y) = b
  simp only [edges, Finset.mem_filter, Finset.mem_univ, true_and, Corner.shuffle,
    Equiv.coe_fn_mk, Corner.move, Corner.input, tape, Parity.combine, Prod.mk.injEq]
  generalize xor (a u) b = v
  cases v <;> simp

def plan (y : Bits d) (b : Bool) : Half :=
  (Corner.offset (Corner.quarter q d) e g p (tape a y b),
    Orbit.spread e g p (Corner.base (Corner.quarter q d) (tape a y b)))

def signal (t s : Bits d) := Q s + Orbit.spread e g p (offset a s t)

theorem exact_phase (s y : Bits d) :
    phase g p (plan a g p e y (smaller a (Parity.combine s y))) s =
      signal a g p e (Parity.combine s y) s := by
  have h := Corner.translated (Corner.quarter q d) e g p Corner.quarter_valid s
    (tape a y (smaller a (Parity.combine s y)))
  rw [align] at h
  unfold signal phase plan
  simp only [← h]
  abel

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def response (t s : Bits d) (v : Bits (n-d)) (X : Masks q (n-d) M) :=
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (0,signal a g p e t s) + exterior g p e v X)) -
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (correction g p e v) + exterior g p e v X))

theorem shift (y s : Bits d) (v : Bits (n-d)) (X : Masks q (n-d) M) :
    response a g p e χ D (Parity.combine s y) s v X =
      sensitivity g p D e χ (pad e (correction g p e v) + exterior g p e v X)
        (plan a g p e y (smaller a (Parity.combine s y)) - correction g p e v) s := by
  unfold response sensitivity
  rw [← exact_phase, affine_score, ← add_assoc, ← pad_sum, sub_add_cancel]

theorem mean (t : Bits d) :
    gapAt g p D e χ (signal a g p e t) =
      𝔼 s, 𝔼 v, 𝔼 X, response a g p e χ D t s v X := by
  rw [gapAt, disintegrate, zero_average g p D e χ]
  simp only [response, Finset.expect_sub_distrib, affine_score]

theorem compare (ε : ℝ)
    (h : ∀ v X y, (𝔼 s : Bits d,
      |response a g p e χ D (Parity.combine s y) s v X|) ≤ ε) :
    (𝔼 t, |gapAt g p D e χ (signal a g p e t)|) ≤ ε := by
  simp only [mean]
  calc
    _ ≤ 𝔼 t, 𝔼 s, 𝔼 v, 𝔼 X, |response a g p e χ D t s v X| := by
      refine Finset.expect_le_expect fun t _ ↦ ?_
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun v _ ↦ ?_)
      exact Finset.abs_expect_le _ _
    _ = 𝔼 y, 𝔼 s, 𝔼 v, 𝔼 X, |response a g p e χ D (Parity.combine s y) s v X| := by
      rw [Finset.expect_comm]
      conv_rhs => rw [Finset.expect_comm]
      symm
      refine Finset.expect_congr rfl fun s _ ↦ ?_
      refine Fintype.expect_equiv (Parity.flipBy s) _ _ fun _ ↦ rfl
    _ ≤ ε := by
      refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
      rw [Finset.expect_comm]
      refine Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_
      rw [Finset.expect_comm]
      exact Finset.expect_le Finset.univ_nonempty fun X _ ↦ h v X y

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k) (A : Order (r k)),
        (𝔼 t, |gapAt (native k) (publicSamples k) L u (fresh k)
          (signal A (native k) (publicSamples k) u t)|) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 2 hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u A
  apply compare
  intro v X y
  simp only [shift]
  let c := correction (native k) (publicSamples k) u v
  let index (b : Bool) : Fin ((2 : Polynomial ℕ).eval k) :=
    ⟨if b then 1 else 0,by cases b <;> simp⟩
  have hj (b : Bool) : decide ((index b).val = 1) = b := by cases b <;> rfl
  have hs := h k L hd u (fun _ ↦ pad u c + exterior (native k) (publicSamples k) u v X)
    (fun j ↦ plan A (native k) (publicSamples k) u y (decide (j.val = 1)) - c)
    (fun s ↦ index (smaller A (Parity.combine s y)))
  simp only [hj] at hs
  exact hs

noncomputable def restoration :=
  𝔼 t, (accept g p D e χ Q - accept g p D e χ (signal a g p e t))

theorem difference :
    |advantage g n p χ D - (|restoration a g p e χ D|)| ≤
      𝔼 t, |gapAt g p D e χ (signal a g p e t)| := by
  rw [genuine g p D e χ]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  unfold gapAt restoration
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    sub_sub_sub_cancel_left]
  refine le_trans ?_ (Finset.abs_expect_le _ _)
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]

theorem approximation {r : ℕ → ℕ} {P : Polynomial ℕ} (hl : Hard r)
    (L : ∀ k, ViewObserver k) (hd : Small L P) (u : ∀ k, LayoutAt r k)
    (A : ∀ k, Order (r k)) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (L k) -
        (|restoration (A k) (native k) (publicSamples k) (u k) (fresh k) (L k)|)|) := by
  obtain ⟨ε,hε,h⟩ := uniform P hl
  refine negligible_of_le ?_ hε
  intro k
  exact ENNReal.ofReal_le_ofReal ((difference _ _ _ _ _ _).trans (h k _ (hd k) (u k) (A k)))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Directed

import FormalProof4FHE.LWE.GSWOneCircularDirected

/-! # Complementing an endpoint along a cut in the original internal game -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit

variable {q n d : ℕ} [NeZero q]
local notation "Edge" => Triangle.Index d
abbrev Flags (d : ℕ) := Triangle.Index d → Bool

def toggle (a : Flags d) (t : Bits d) : Flags d := fun u ↦
  xor (a u) (xor (t (Half.pair u).1) (t (Half.pair u).2))

def products (a : Flags d) (s : Bits d) : Pivots q d := fun u ↦
  -(binaryEmbed s (Half.pair u).1 *
    (if xor (s (Half.pair u).2) (a u) then 1 else 0))

def slope (a : Flags d) (i : Fin d) : Pivots q d :=
  fun u ↦ if i = (Half.pair u).1 ∧ a u = false then 1 else 0

omit [NeZero q] in
theorem clean (s : Bits d) :
    products (q := q) (fun _ ↦ false) s = Triangle.signal 0 s := by
  funext u
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
  simp [products, Half.pair_rank, Triangle.signal_rank, binaryEmbed]

omit [NeZero q] in
theorem combine (a : Flags d) (s y : Bits d) :
    products (q := q) (toggle a (Parity.combine s y)) s =
      -(∑ i, (binaryEmbed s i : ZMod q) • slope (toggle a y) i) := by
  funext u
  obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
  simp only [products, toggle, Half.pair_rank, Parity.combine, Pi.neg_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, slope, ite_and, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases a (Triangle.rank i j h) <;> cases hs : s i <;> cases s j <;>
    cases y i <;> cases y j <;> simp [binaryEmbed,hs]

variable (a : Flags d) (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Half" => BatchTranscript (ZMod q) d M

def gamePhase (s : Bits d) := Orbit.spread e g p (products a s)

def plan (y : Bits d) : Half :=
  (fun i ↦ Orbit.spread e g p (slope (toggle a y) i),0)

theorem exact_phase (s y : Bits d) :
    phase g p (plan a g p e y) s = gamePhase (toggle a (Parity.combine s y)) g p e s := by
  have h := congrArg (Corner.linear e g p) (combine (q := q) a s y)
  simp only [map_neg, map_sum, map_smul] at h
  rw [phase, plan, zero_sub]
  refine Eq.trans ?_ h.symm
  congr 1
  funext j
  rw [Finset.sum_apply]
  rfl

theorem genuine_phase (s : Bits d) :
    gamePhase (fun _ ↦ false) g p e s = Restriction.internal e g p s := by
  rw [gamePhase,clean,Orbit.phase]

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)

noncomputable def response (t s : Bits d) (v : Bits (n-d)) (X : Masks q (n-d) M) :=
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (0,gamePhase (toggle a t) g p e s) + exterior g p e v X)) -
  score (Twin.fixed χ M s)
    (onHalf g p D e (pad e (correction g p e v) + exterior g p e v X))

theorem shift (y s : Bits d) (v : Bits (n-d)) (X : Masks q (n-d) M) :
    response a g p e χ D (Parity.combine s y) s v X =
      sensitivity g p D e χ (pad e (correction g p e v) + exterior g p e v X)
        (plan a g p e y - correction g p e v) s := by
  unfold response sensitivity
  rw [← exact_phase, affine_score, ← add_assoc, ← pad_sum, sub_add_cancel]

theorem mean (t : Bits d) :
    gapAt g p D e χ (gamePhase (toggle a t) g p e) =
      𝔼 s, 𝔼 v, 𝔼 X, response a g p e χ D t s v X := by
  rw [gapAt, disintegrate, zero_average g p D e χ]
  simp only [response, Finset.expect_sub_distrib, affine_score]

theorem compare (ε : ℝ)
    (h : ∀ v X y, (𝔼 s : Bits d,
      |response a g p e χ D (Parity.combine s y) s v X|) ≤ ε) :
    (𝔼 t, |gapAt g p D e χ (gamePhase (toggle a t) g p e)|) ≤ ε := by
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
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k) (A : Flags (r k)),
        (𝔼 t, |gapAt (native k) (publicSamples k) L u (fresh k)
          (gamePhase (toggle A t) (native k) (publicSamples k) u)|) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u A
  apply compare
  intro v X y
  simp only [shift]
  let c := correction (native k) (publicSamples k) u v
  exact h k L hd u (fun _ ↦ pad u c + exterior (native k) (publicSamples k) u v X)
    (fun _ ↦ plan A (native k) (publicSamples k) u y - c)
    (fun _ ↦ ⟨0, by simp⟩)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch

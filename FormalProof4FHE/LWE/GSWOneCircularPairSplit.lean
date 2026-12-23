import FormalProof4FHE.LWE.GSWOneCircularCorner
import FormalProof4FHE.LWE.GSWOneCircularReorderSelected

/-! # Randomizing only the pairs selected by a two-corner predicate -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.PairSplit
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Orbit

variable {q n d : ℕ} [NeZero q]
local notation "Edge" => Triangle.Index d

/-- Each unordered pair has its own two distinct input words. -/
structure Rule (d : ℕ) where
  first : Corner.Tape d
  second : Corner.Tape d
  distinct : ∀ u, first u ≠ second u

variable (a : Rule d)

def active (s : Bits d) (u : Edge) : Prop :=
  Corner.input s u = a.first u ∨ Corner.input s u = a.second u

instance (s : Bits d) (u : Edge) : Decidable (active a s u) := by
  unfold active
  infer_instance

def table (z : Pivots q d) : Corner.Table q d := fun u x ↦
  (if x = a.first u then z u else 0) + (if x = a.second u then 1 - z u else 0)

omit [NeZero q] in
theorem valid (z : Pivots q d) : Corner.Valid (table a z) := by
  intro u
  have h (x : Bool × Bool) (r : ZMod q) :
      (if (false,false) = x then r else 0) + (if (false,true) = x then r else 0) +
      (if (true,false) = x then r else 0) + (if (true,true) = x then r else 0) = r := by
    rcases x with ⟨b,c⟩
    cases b <;> cases c <;> simp
  unfold table
  linear_combination h (a.first u) (z u) + h (a.second u) (1 - z u)

def relabel (s : Bits d) : Equiv.Perm (Pivots q d) where
  toFun z u := Corner.sign (Corner.input s u) *
    (if Corner.input s u = a.second u then 1 - z u else z u)
  invFun z u := if Corner.input s u = a.second u then
      1 - Corner.sign (Corner.input s u) * z u else Corner.sign (Corner.input s u) * z u
  left_inv z := by
    funext u
    simp only [Corner.sign]
    split_ifs <;> ring
  right_inv z := by
    funext u
    simp only [Corner.sign]
    split_ifs <;> ring

def retain (s : Bits d) (z : Pivots q d) : Pivots q d :=
  fun u ↦ if active a s u then z u else 0

omit [NeZero q] in
theorem perturb (s : Bits d) (z : Pivots q d) :
    Corner.deviation (table a z) s (Corner.shuffle s (fun _ ↦ (false,false))) =
      retain a s (relabel a s z) := by
  funext u
  have h := a.distinct u
  simp only [Corner.deviation, Corner.shuffle, Equiv.coe_fn_mk, Corner.move,
    Bool.xor_false, Prod.mk.eta, table, retain, active, relabel]
  split_ifs <;> simp_all

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Q" => Restriction.internal e g p

def sim (z : Pivots q d) : BatchTranscript (ZMod q) d M :=
  (Corner.offset (table a z) e g p (fun _ ↦ (false,false)),
   Orbit.spread e g p (Corner.base (table a z) (fun _ ↦ (false,false))))

theorem exact_phase (z : Pivots q d) (s : Bits d) :
    Circuit.phase g p (sim a g p e z) s = Q s + Orbit.spread e g p (retain a s (relabel a s z)) := by
  have h := Corner.translated (table a z) e g p (valid a z) s (fun _ ↦ (false,false))
  rw [perturb] at h
  unfold Circuit.phase sim
  simp only [← h]
  abel

variable (χ : ProbComp (ZMod q)) (D : Observer g n p)
  {m : ℕ} (rules : Fin m → Rule d) (pick : Bits d → Fin m)

/-- A single independent uniform residue per selected pair, shared across
both orientations and all levels. All unselected pairs keep their phase. -/
noncomputable def hybrid :=
  𝔼 z : Pivots q d, accept g p D e χ (fun s ↦
    Q s + Orbit.spread e g p (retain (rules (pick s)) s z))

theorem average :
    hybrid g p e χ D rules pick - Pr[= true | zero g n p χ >>= D].toReal =
      𝔼 z : Pivots q d, gapAt g p D e χ
        (fun s ↦ Circuit.phase g p (sim (rules (pick s)) g p e z) s) := by
  unfold gapAt hybrid
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  apply sub_left_inj.mpr
  simp only [disintegrate, exact_phase]
  rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  symm
  refine Fintype.expect_equiv (relabel (q := q) (rules (pick s)) s) _ _ fun z ↦ ?_
  rfl

variable (b : Bits (n-d)) (B : Masks q (n-d) (errorCount g n p))

/-- Conditional acceptance gap against the zero key, keeping the same
exterior assignment, exterior masks and hidden secret in both terms. -/
noncomputable def conditional (s : Bits d) (z : Pivots q d) :=
  score (Twin.fixed χ M s) (onHalf g p D e
    (pad e (0,Q s + Orbit.spread e g p (retain a s z)) + exterior g p e b B)) -
  score (Twin.fixed χ M s) (onHalf g p D e
    (pad e (correction g p e b) + exterior g p e b B))

theorem conditional_eq (z : Pivots q d) (s : Bits d) :
    conditional a g p e χ D b B s (relabel a s z) =
      sensitivity g p D e χ (pad e (correction g p e b) + exterior g p e b B)
        (sim a g p e z - correction g p e b) s := by
  unfold conditional sensitivity
  rw [← exact_phase, affine_score, ← add_assoc, ← pad_sum, sub_add_cancel]

theorem absolute :
    (𝔼 s : Bits d, 𝔼 z : Pivots q d, |conditional a g p e χ D b B s z|) =
      𝔼 z : Pivots q d, 𝔼 s : Bits d,
        |sensitivity g p D e χ (pad e (correction g p e b) + exterior g p e b B)
          (sim a g p e z - correction g p e b) s| := by
  symm
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  refine Fintype.expect_equiv (relabel a s) _ _ fun z ↦ ?_
  rw [conditional_eq]

def crossing (d : ℕ) : Rule d :=
  ⟨fun _ ↦ (false,true), fun _ ↦ (true,false), fun _ ↦ by decide⟩

theorem active_crossing (s : Bits d) (u : Edge) :
    active (crossing d) s u ↔ s (Half.pair u).1 ≠ s (Half.pair u).2 := by
  unfold active crossing Corner.input
  cases s (Half.pair u).1 <;> cases s (Half.pair u).2 <;> simp

theorem origin :
    advantage g n p χ D =
      |𝔼 s, 𝔼 v, 𝔼 X, conditional (crossing d) g p e χ D v X s 0| := by
  have hz (s : Bits d) : retain (crossing d) s (0 : Pivots q d) = 0 := by
    funext i
    simp [retain]
  rw [genuine g p D e χ, gapAt, disintegrate, zero_average g p D e χ]
  simp only [conditional, hz, Orbit.spread_zero, add_zero, Finset.expect_sub_distrib,
    affine_score]

noncomputable def change (select : Bits d → Bits (n-d) → Masks q (n-d) (errorCount g n p) →
    Pivots q d → Fin m) :=
  𝔼 s, 𝔼 v, 𝔼 X, 𝔼 z,
    (conditional (crossing d) g p e χ D v X s 0 -
      conditional (rules (select s v X z)) g p e χ D v X s z)

theorem finite (select : Bits d → Bits (n-d) → Masks q (n-d) (errorCount g n p) →
    Pivots q d → Fin m) (ε : ℝ)
    (h : ∀ i v X, (𝔼 s, 𝔼 z, |conditional (rules i) g p e χ D v X s z|) ≤ ε) :
    |advantage g n p χ D - (|change g p e χ D rules select|)| ≤ m * ε := by
  rw [origin g p e χ D, change]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty,
    sub_sub_cancel]
  rw [Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun v _ ↦ ?_)
  rw [Finset.expect_comm]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun X _ ↦ ?_)
  refine (Finset.abs_expect_le _ _).trans ?_
  calc
    _ ≤ 𝔼 s, 𝔼 z, ∑ i, |conditional (rules i) g p e χ D v X s z| := by
      apply Finset.expect_le_expect
      intro s _
      refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun z _ ↦ ?_)
      exact Finset.single_le_sum (f := fun i ↦ |conditional (rules i) g p e χ D v X s z|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ (select s v X z))
    _ = ∑ i, 𝔼 s, 𝔼 z, |conditional (rules i) g p e χ D v X s z| := by
      simp only [Finset.expect_sum_comm]
    _ ≤ ∑ _ : Fin m, ε := Finset.sum_le_sum fun i _ ↦ h i v X
    _ = _ := by simp [nsmul_eq_mul]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem uniform {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (A : Fin (N.eval k) → Rule (r k)) (sel : Bits (r k) → Fin (N.eval k)),
        |hybrid (native k) (publicSamples k) u (fresh k) L A sel -
          Pr[= true | zero (native k) (dimension k) (publicSamples k) (fresh k) >>= L].toReal| ≤
          ε k := by
  obtain ⟨ε,hε,h⟩ := selected P N hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u A sel
  rw [average]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_)
  exact h k L hd u (fun i ↦ sim (A i) (native k) (publicSamples k) u z) sel

theorem uniform_absolute {r : ℕ → ℕ} (P : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (A : Rule (r k)) b B,
        (𝔼 s, 𝔼 z, |conditional A (native k) (publicSamples k) u (fresh k) L b B s z|) ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine ⟨ε,hε,?_⟩
  intro k L hd u A v X
  rw [absolute]
  refine Finset.expect_le Finset.univ_nonempty fun z _ ↦ ?_
  let c := correction (native k) (publicSamples k) u v
  exact h k L hd u (fun _ ↦ pad u c + exterior (native k) (publicSamples k) u v X)
    (fun _ ↦ sim A (native k) (publicSamples k) u z - c)
    (fun _ ↦ ⟨0,by simp⟩)

theorem adaptive {r : ℕ → ℕ} (P N : Polynomial ℕ) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (L : ViewObserver k), Within P k L → ∀ (u : LayoutAt r k)
        (A : Fin (N.eval k) → Rule (r k)) sel,
        |advantage (native k) (dimension k) (publicSamples k) (fresh k) L -
          (|change (native k) (publicSamples k) u (fresh k) L A sel|)| ≤ ε k := by
  obtain ⟨ε,hε,h⟩ := uniform_absolute P hl
  refine ⟨fun k ↦ ((N.eval k : ℕ) : ℝ) * ε k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hε N)
    intro k
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  · intro k L hd u A sel
    exact finite _ _ _ _ _ _ _ _ (fun i ↦ h k L hd u (A i))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.PairSplit

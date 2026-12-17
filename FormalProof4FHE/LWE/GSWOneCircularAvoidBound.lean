import FormalProof4FHE.LWE.GSWOneCircularAvoidCells

/-! # The sole unpooled contribution comes from runs hitting every block -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Avoid
open GSWSampling Restriction Extrapolate GSWStoredSecurityView GSWMixedStoredView

variable {q n d l h N : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (E : Fin N → Fin d ⊕ Fin l ≃ Fin n)
local notation "M" => errorCount g n p

def hits (u : Fin h → Fin M) :=
  Finset.univ.biUnion fun j ↦ Finset.univ.filter fun i ↦ touches (E i) g p (u j) = true

theorem hit_all (u : Fin h → Fin M) :
    route g p E u = none ↔ (hits g p E u).card = N := by
  conv_rhs => rhs; rw [← Fintype.card_fin N]
  rw [none_iff, Finset.card_eq_iff_eq_univ]
  simp [hits, Finset.ext_iff]

variable {C : Type} (coins : ProbComp C)
  (T : Challenge g n p → C → Sketch.Tree (Fin (errorCount g n p)) (ZMod q) h)

def view := observe g p (read M) coins T

def rest := branch g p (read M) coins T (route g p E) none

def Sparse := ∀ A c b,
  (hits g p E (Sketch.Tree.path b (T A c))).card < N

theorem rest_false (hs : Sparse g p E T) (v : StoredView g n p) :
    Sketch.accept (rest g p E coins T v) = 0 := by
  let X := readView g (maskingView g v)
  have hn (c : C) : route g p E (Sketch.Tree.path X.2 (T X.1 c)) ≠ none :=
    mt (hit_all g p E _).mp (hs X.1 c X.2).ne
  change Sketch.accept (coins >>= fun c ↦ keep (route g p E) none (T X.1 c) X.2) = 0
  simp only [keep, ite_eq_right (hn _)]
  simp [Sketch.accept]

variable [NeZero N]

def test := pooled g p E (fun i ↦ branch g p (read M) coins T (route g p E) (some i))

theorem sparse_bound [Fintype C] (χ : ProbComp (ZMod q)) (hs : Sparse g p E T) :
    advantage g n p χ (view g p coins T) ≤
      (N:ℝ) * LearningWithErrors.realAdvantage (binary d M χ) (test g p E coins T) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p (view g p coins T)) := by
  have hr : delta (real g n p χ) (ideal g n p) (rest g p E coins T) = 0 := by
    have he (X : ProbComp (StoredView g n p)) : score X (rest g p E coins T) = 0 := by
      have ha := Sketch.linear X (rest g p E coins T) (fun _ : Empty ↦ (0:ℝ))
        (fun _ _ ↦ pure false) (fun v ↦ by simp [rest_false g p E coins T hs])
      simpa [Sketch.score, Sketch.accept, score] using ha
    rw [delta, he, he, sub_self]
  have hb := adaptive_bound g p (read M) coins T (route g p E) E χ (routed g p E)
  unfold rest at hr
  rw [hr, abs_zero, zero_add] at hb
  exact hb

end FormalProof4FHE.LWE.GSWOneCircular.Avoid

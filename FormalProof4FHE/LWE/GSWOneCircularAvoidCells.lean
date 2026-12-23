import FormalProof4FHE.LWE.GSWOneCircularAvoidTree

/-! # Reading every public body while routing by internal quadratic queries -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Avoid
open GSWSampling Restriction GSWQuadraticPreimageGSW

variable {q n d l h N : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ)

def inside (j : Fin n) : Bool := (e.symm j).isLeft

omit [NeZero q] in
theorem outside (j : Fin n) (hj : inside e j = false) (a : Fin d → Bool) :
    hidden e a j = (0 : ZMod q) := by
  unfold inside at hj
  unfold Restriction.hidden join
  cases he : e.symm j <;> simp [he] at hj ⊢

def touches : Fin (errorCount g n p) → Bool :=
  Fin.addCases (fun _ ↦ false) fun c ↦
    match (fullLayout g n).coordinate c with
    | none => false
    | some j => decide (j ≠ encryptedIndex g c) && inside e (encryptedIndex g c) && inside e j

theorem safe (u : Fin (errorCount g n p)) (hu : touches e g p u = false) (a : Fin d → Bool) :
    internal e g p a u = 0 := by
  revert hu
  refine Fin.addCases (m := p) (n := columns g n) (fun i ↦ ?_) (fun c ↦ ?_) u
  · simp [internal, Layout.cross]
  simp only [internal, Layout.cross, touches, Fin.addCases_right]
  cases hc : (fullLayout g n).coordinate c with
  | none => simp [quadratic_eq_zero_of_body g c hc]
  | some j =>
    by_cases hj : j = encryptedIndex g c
    · subst j
      simp [quadratic_eq_zero_of_diagonal g c hc]
    by_cases hi : inside e (encryptedIndex g c) = false
    · simp [quadratic, hc, hj, dotProduct, mulVec, mul_ite, outside e _ hi a]
    by_cases h : inside e j = false
    · simp [quadratic, hc, hj, dotProduct, mulVec, outside e _ h a]
    simp [hj, Bool.eq_true_of_not_eq_false hi, Bool.eq_true_of_not_eq_false h]

def read (m : ℕ) (j : Fin m) : Sketch.Vec q m →+ ZMod q where
  toFun b := b j
  map_zero' := rfl
  map_add' _ _ := rfl

variable (E : Fin N → Fin d ⊕ Fin l ≃ Fin n)
local notation "M" => errorCount g n p

def free (u : Fin h → Fin M) :=
  Finset.univ.filter fun i ↦ ∀ j, touches (E i) g p (u j) = false

def route (u : Fin h → Fin M) : Option (Fin N) :=
  if hs : (free g p E u).Nonempty then some ((free g p E u).min' hs) else none

theorem routed :
    Sound g p (read M) (route (h := h) g p E) E := by
  intro u i hi j a
  unfold route at hi
  split at hi
  next hs =>
    obtain rfl := Option.some.inj hi
    exact safe _ _ _ _ ((Finset.mem_filter.mp ((free g p E u).min'_mem hs)).2 j) a
  next => contradiction

theorem none_iff (u : Fin h → Fin M) :
    route g p E u = none ↔ ∀ i, ∃ j, touches (E i) g p (u j) = true := by
  have he : route g p E u = none ↔ ¬(free g p E u).Nonempty := by
    unfold route
    split <;> simp_all
  rw [he]
  simp only [Finset.Nonempty, free, Finset.mem_filter, Finset.mem_univ, true_and, not_exists,
    not_forall, Bool.not_eq_false]

end FormalProof4FHE.LWE.GSWOneCircular.Avoid

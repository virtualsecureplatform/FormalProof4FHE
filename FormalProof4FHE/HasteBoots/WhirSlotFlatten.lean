module
public import FormalProof4FHE.HasteBoots.WhirFinishedAudit

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirSlotFlatten
noncomputable section

variable {A : Type} {m : ℕ} (h : Fin m → ℕ) (f : (i : Fin m) → Fin (h i) → A)

def joined := (List.ofFn fun i => List.ofFn (f i)).flatten

theorem length : (joined h f).length = ∑ i, h i := by
  induction m with
  | zero => simp [joined]
  | succ m ih =>
    rw [joined,List.ofFn_succ,List.flatten_cons,List.length_append,List.length_ofFn,Fin.sum_univ_succ]
    exact congrArg (h 0 + ·) (ih (fun i => h i.succ) (fun i => f i.succ))

def before (i : Fin m) := ∑ j : Fin i.val, h (Fin.castLE i.isLt.le j)

theorem get (i : Fin m) (j : Fin (h i)) :
    (joined h f)[before h i + j.val]? = some (f i j) := by
  induction m with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    rw [joined,List.ofFn_succ,List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      have z : before h 0 = 0 := by simp [before]
      rw [z,zero_add,List.getElem?_append_left (by simp)]
      simp [j.isLt]
    | succ i =>
      have e : before h i.succ = h 0 + before (fun l : Fin m => h l.succ) i := by
        unfold before
        exact Fin.sum_univ_succ (fun j : Fin (i.val+1) => h (Fin.castLE i.succ.isLt.le j))
      rw [e,add_assoc,List.getElem?_append_right (by rw [List.length_ofFn];omega),
        List.length_ofFn,Nat.add_sub_cancel_left]
      exact ih (fun l => h l.succ) (fun l => f l.succ) i j

theorem flatten (g : Fin (∑ i, h i) → A)
    (eq : ∀ i j, g (finSigmaFinEquiv (n := h) ⟨i,j⟩) = f i j) :
    List.ofFn g = joined h f := by
  apply List.ext_getElem
  · rw [List.length_ofFn,length]
  intro i hi hj
  have lt : i < ∑ i, h i := by simpa using hi
  obtain ⟨⟨s,j⟩,e⟩ := (finSigmaFinEquiv (n := h)).surjective ⟨i,lt⟩
  have pos : before h s + j.val = i := by
    have t := congrArg Fin.val e
    rw [finSigmaFinEquiv_apply] at t
    exact t
  have atRow := get h f s j
  rw [pos,List.getElem?_eq_getElem hj,← eq s j,e] at atRow
  rw [List.getElem_ofFn]
  exact (Option.some.inj atRow).symm

end
end FormalProof4FHE.HasteBoots.WhirSlotFlatten

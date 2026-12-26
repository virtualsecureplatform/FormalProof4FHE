module
public import FormalProof4FHE.TFHE.PBSLevelSevenPairs
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic

def fold (a : C) : Fin 65 :=
  if h : a.val ≤ 64 then ⟨a.val,by omega⟩ else ⟨128 - a.val,by omega⟩

def lift65 (i : Fin 65) : C := ⟨i.val,by omega⟩

theorem fold_neg (a : C) : fold (-a) = fold a :=
  (by decide +kernel : ∀ a : C, fold (-a) = fold a) a

theorem fold_cases (a : C) : a = lift65 (fold a) ∨ -a = lift65 (fold a) :=
  (by decide +kernel : ∀ a : C, a = lift65 (fold a) ∨ -a = lift65 (fold a)) a

theorem row_fold (n : ℕ) (a : C) : (row n a).Perm (row n (lift65 (fold a))) := by
  rcases fold_cases a with h | h
  · rw [←h]
  rw [←h]
  exact (row_neg n a).symm

theorem paths_fold (b c : C) :
    paths (row 4 1 ++ row 8 b ++ row 8 c) 0 =
      paths (row 4 1 ++ row 8 (lift65 (fold b)) ++ row 8 (lift65 (fold c))) 0 := by
  exact perm 0 (((row_fold 8 b).append_left (row 4 1)).append (row_fold 8 c))

theorem paths_comm65 (b c : Fin 65) :
    paths (row 4 1 ++ row 8 (lift65 b) ++ row 8 (lift65 c)) 0 =
      paths (row 4 1 ++ row 8 (lift65 c) ++ row 8 (lift65 b)) 0 := by
  rw [List.append_assoc,List.append_assoc]
  exact perm 0 (List.perm_append_comm.append_left (row 4 1))

def dropVal : ℕ → C → List C → List C
  | 0, _, L => L
  | _+1, _, [] => []
  | k+1, a, b :: L => if b = a then dropVal k a L else b :: dropVal (k+1) a L

theorem dropVal_perm : ∀ {k : ℕ} {a : C} {L : List C}, k ≤ L.count a →
    (List.replicate k a ++ dropVal k a L).Perm L
  | 0, _, _, _ => by simp [dropVal]
  | k+1, a, [], h => by simp at h
  | k+1, a, b :: L, h => by
    by_cases hb : b = a
    · subst hb
      simp only [dropVal,↓reduceIte,List.replicate_succ,List.cons_append]
      have hk : k ≤ L.count b := by
        simp only [List.count_cons,BEq.rfl,↓reduceIte] at h
        omega
      exact (dropVal_perm hk).cons b
    · simp only [dropVal,hb,↓reduceIte]
      have hk : k + 1 ≤ L.count a := by
        have hne : (b == a) = false := beq_false_of_ne hb
        simpa only [List.count_cons,hne,Bool.false_eq_true,↓reduceIte,Nat.add_zero] using h
      exact List.perm_middle.trans ((dropVal_perm hk).cons b)

def insertMatch (g : C → C → Bool) (x : C) : List C → Option (C × List C)
  | [] => none
  | y :: ys =>
    if g x y then some (y, ys)
    else match insertMatch g x ys with
      | none => none
      | some (z, zs) => some (z, y :: zs)

theorem insertMatch_good {g : C → C → Bool} {x y : C} {us us' : List C}
    (h : insertMatch g x us = some (y, us')) : g x y = true := by
  induction us generalizing y us' with
  | nil => simp [insertMatch] at h
  | cons w ws ih =>
    unfold insertMatch at h
    by_cases hg : g x w = true
    · simp only [hg,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h
      rwa [←h.1]
    · have hgf : g x w = false := Bool.eq_false_iff.mpr hg
      simp only [hgf,Bool.false_eq_true,↓reduceIte] at h
      cases hm : insertMatch g x ws with
      | none => rw [hm] at h; simp at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp only [hm,Option.some.injEq,Prod.mk.injEq] at h
        rw [←h.1]
        exact ih hm

theorem insertMatch_perm {g : C → C → Bool} {x y : C} {us us' : List C}
    (h : insertMatch g x us = some (y, us')) : (y :: us').Perm us := by
  induction us generalizing y us' with
  | nil => simp [insertMatch] at h
  | cons w ws ih =>
    unfold insertMatch at h
    by_cases hg : g x w = true
    · simp only [hg,↓reduceIte,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨h1,h2⟩
      rw [←h1,←h2]
    · have hgf : g x w = false := Bool.eq_false_iff.mpr hg
      simp only [hgf,Bool.false_eq_true,↓reduceIte] at h
      cases hm : insertMatch g x ws with
      | none => rw [hm] at h; simp at h
      | some p =>
        rcases p with ⟨z,zs⟩
        simp only [hm,Option.some.injEq,Prod.mk.injEq] at h
        rcases h with ⟨h1,h2⟩
        rw [←h1,←h2]
        exact (List.Perm.swap w z zs).trans ((ih hm).cons w)

theorem insertMatch_none {g : C → C → Bool} {x : C} {us : List C}
    (h : insertMatch g x us = none) : ∀ y ∈ us, g x y = false := by
  induction us with
  | nil => intro _ hy; simp at hy
  | cons w ws ih =>
    unfold insertMatch at h
    by_cases hg : g x w = true
    · simp [hg] at h
    · have hgf : g x w = false := Bool.eq_false_iff.mpr hg
      simp only [hgf,Bool.false_eq_true,↓reduceIte] at h
      have hnone : insertMatch g x ws = none := by
        cases hm : insertMatch g x ws with
        | none => rfl
        | some p => rw [hm] at h; simp at h
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hgf
      · exact ih hnone y hy

def greedyMatch (g : C → C → Bool) : List C → List (C × C) × List C
  | [] => ([], [])
  | x :: xs =>
    let r := greedyMatch g xs
    match insertMatch g x r.2 with
    | some (y, us') => ((x, y) :: r.1, us')
    | none => (r.1, x :: r.2)

theorem greedyMatch_perm (g : C → C → Bool) (L : List C) :
    (flatPairs (greedyMatch g L).1 ++ (greedyMatch g L).2).Perm L := by
  induction L with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    unfold greedyMatch
    dsimp only
    cases hm : insertMatch g x (greedyMatch g xs).2 with
    | none =>
      exact List.perm_middle.trans (ih.cons x)
    | some p =>
      rcases p with ⟨y, us'⟩
      simp only [flatPairs,List.cons_append]
      have hp : (y :: (flatPairs (greedyMatch g xs).1 ++ us')).Perm
          (flatPairs (greedyMatch g xs).1 ++ y :: us') := List.perm_middle.symm
      exact (hp.trans (((insertMatch_perm hm).append_left _).trans ih)).cons x

theorem greedyMatch_good (g : C → C → Bool) (L : List C) :
    ∀ p ∈ (greedyMatch g L).1, g p.1 p.2 = true := by
  induction L with
  | nil => intro _ hp; simp [greedyMatch] at hp
  | cons x xs ih =>
    unfold greedyMatch
    dsimp only
    cases hm : insertMatch g x (greedyMatch g xs).2 with
    | none => exact ih
    | some q =>
      rcases q with ⟨y, us'⟩
      dsimp only
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact insertMatch_good hm
      · exact ih p hp

theorem greedyMatch_indep (g : C → C → Bool)
    (hsym : ∀ a b, g a b = g b a) (hirr : ∀ a, g a a = false) (L : List C) :
    ∀ a ∈ (greedyMatch g L).2, ∀ b ∈ (greedyMatch g L).2, g a b = false := by
  induction L with
  | nil => intro _ ha; simp [greedyMatch] at ha
  | cons x xs ih =>
    unfold greedyMatch
    dsimp only
    cases hm : insertMatch g x (greedyMatch g xs).2 with
    | some q =>
      rcases q with ⟨y, us'⟩
      dsimp only
      have hsub : ∀ z ∈ us', z ∈ (greedyMatch g xs).2 := fun z hz =>
        (insertMatch_perm hm).subset (List.mem_cons_of_mem y hz)
      exact fun a ha b hb => ih a (hsub a ha) b (hsub b hb)
    | none =>
      dsimp only
      have hn := insertMatch_none hm
      intro a ha b hb
      rcases List.mem_cons.mp ha with ha | ha <;> rcases List.mem_cons.mp hb with hb | hb
      · rw [ha,hb]; exact hirr x
      · rw [ha]; exact hn b hb
      · rw [hb]; exact (hsym a x).trans (hn a ha)
      · exact ih a ha b hb
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

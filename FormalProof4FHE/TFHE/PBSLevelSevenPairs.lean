module
public import FormalProof4FHE.TFHE.PBSLevelSevenPerm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSeven
open Double Triple.Dormant Transcript Harmonic
open scoped Classical

theorem cross (A B U V : List C) :
    (A ++ B ++ (U ++ V)).Perm (A ++ U ++ (B ++ V)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc B U V).append_left A

def stretch : ℕ → List C → List C
  | 0, u => u
  | k+1, u => stretch k u ++ opposite (stretch k u)

theorem distribute (L R : List C) (k : ℕ) :
    (stretch k (L++R)).Perm (stretch k L ++ stretch k R) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    simp only [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun a => -a)))
    rw [List.map_append]
    exact cross _ _ _ _

theorem repeated (k : ℕ) (a : C) :
    (stretch (k+1) [a]).Perm (List.replicate (2^k) a ++ List.replicate (2^k) (-a)) := by
  induction k with
  | zero => exact List.Perm.refl _
  | succ k ih =>
    rw [stretch]
    apply List.Perm.trans (ih.append (ih.map (fun b => -b)))
    simp only [List.map_append,List.map_replicate,neg_neg,pow_succ,
      Nat.mul_two,List.replicate_add]
    exact (((List.perm_append_comm).append_left _).trans (cross _ _ _ _))

def row (n : ℕ) (a : C) := List.replicate n a ++ List.replicate n (-a)

theorem row_neg (n : ℕ) (a : C) : (row n (-a)).Perm (row n a) := by
  simp only [row,neg_neg]
  exact List.perm_append_comm

theorem row_opposite (n : ℕ) (a : C) : (opposite (row n a)).Perm (row n a) := by
  simp only [row,opposite,List.map_append,List.map_replicate,neg_neg]
  exact List.perm_append_comm

theorem row_symm (n : ℕ) (a : C) (z : Pos) : paths (row n a) (-z) = paths (row n a) z := by
  rw [←reverse_sign (row n a) z]
  exact (perm (-z) (row_opposite n a)).symm

def cost (G : List C) (k : ℕ) (L : List C) :=
  paths (G ++ opposite G ++ stretch k L) 0

theorem layer (G L : List C) (k : ℕ) :
    collision (G ++ stretch k L) = cost G (k+1) L := by
  rw [collision,cost,stretch]
  apply perm
  simp only [opposite,List.map_append]
  exact cross _ _ _ _

theorem symmetric (G L : List C) (k : ℕ) :
    cost (opposite G) k L = cost G k L := by
  have hh : opposite (opposite G) = G := by simp [opposite]
  rw [cost,cost,hh]
  exact perm 0 (List.perm_append_comm.append_right _)

theorem halves (G L R : List C) (k : ℕ) {M : ℕ}
    (hL : cost G (k+1) L ≤ M) (hR : cost G (k+1) R ≤ M) :
    cost G k (L++R) ≤ M := by
  have hu := (distribute L R k).append_left (G ++ opposite G)
  have he := hu.trans (cross _ _ _ _)
  rw [cost,perm 0 he]
  apply join
  · rwa [layer]
  rwa [layer,symmetric]

def flatPairs : List (C × C) → List C
  | [] => []
  | p :: ps => p.1 :: p.2 :: flatPairs ps

theorem flatPairs_append (P Q : List (C × C)) :
    flatPairs (P ++ Q) = flatPairs P ++ flatPairs Q := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp [flatPairs,ih]

theorem flatPairs_length (P : List (C × C)) :
    (flatPairs P).length = 2 * P.length := by
  induction P with
  | nil => rfl
  | cons p ps ih => simp [flatPairs,ih]; omega

theorem reduce_pairs (G : List C) (k : ℕ) {M : ℕ} (m : ℕ) (P : List (C × C))
    (hl : P.length = 2^m) (h : ∀ p ∈ P, cost G (k+m) [p.1, p.2] ≤ M) :
    cost G k (flatPairs P) ≤ M := by
  induction m generalizing k P with
  | zero =>
    obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp hl
    exact h p (List.mem_singleton_self p)
  | succ m ih =>
    rw [pow_succ] at hl
    rw [←List.take_append_drop (2^m) P,flatPairs_append]
    apply halves
    · refine ih (k+1) _ (by rw [List.length_take]; omega) fun p hp => ?_
      rw [show k+1+m = k+(m+1) by omega]
      exact h p (List.mem_of_mem_take hp)
    refine ih (k+1) _ (by rw [List.length_drop]; omega) fun p hp => ?_
    rw [show k+1+m = k+(m+1) by omega]
    exact h p (List.mem_of_mem_drop hp)

theorem pair_three {M : ℕ} (z : Pos) (P : List (C × C)) (hl : P.length = 16)
    (h : ∀ p ∈ P, paths (row 4 1 ++ row 8 p.1 ++ row 8 p.2) 0 ≤ M) :
    paths (List.replicate 8 1 ++ flatPairs P) z ≤ M := by
  let G := List.replicate 4 (1 : C)
  have hh (p : C × C) (hp : p ∈ P) : cost G 4 [p.1, p.2] ≤ M := by
    have hd : (stretch 4 ([p.1] ++ [p.2])).Perm (row 8 p.1 ++ row 8 p.2) :=
      (distribute [p.1] [p.2] 4).trans ((repeated 3 p.1).append (repeated 3 p.2))
    rw [cost,show [p.1, p.2] = [p.1] ++ [p.2] from rfl,perm 0 (hd.append_left (G ++ opposite G)),
      ←List.append_assoc]
    simpa only [G,opposite,List.map_replicate,row] using h p hp
  have he (U : List (C × C)) (hu : U.length = 8) (hm : ∀ p ∈ U, p ∈ P) :
      collision (G ++ flatPairs U) ≤ M := by
    rw [show flatPairs U = stretch 0 (flatPairs U) from rfl,layer]
    exact reduce_pairs G 1 3 U hu fun p hp => hh p (hm p hp)
  rw [show (8:ℕ) = 4 + 4 from rfl,List.replicate_add,
    ←List.take_append_drop 8 P,flatPairs_append,perm z (cross _ _ _ _)]
  exact join _ _ _ (he _ (by rw [List.length_take]; omega) fun _ hp => List.mem_of_mem_take hp)
    (he _ (by rw [List.length_drop]; omega) fun _ hp => List.mem_of_mem_drop hp)
end Circuit.LevelSeven
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

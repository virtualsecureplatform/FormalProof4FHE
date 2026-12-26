module
public import FormalProof4FHE.TFHE.PBSPanelMatrix
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Panel
open Triple.Dormant Nibble

def span (c : Cipher) (R : Col → Cipher) :=
  ∀ d, coeff c d = ∑ j, weight j * coeff (R j) d

def probes (x c : Cipher) (R : Col → Cipher) :=
  ∀ k : Col, ∃ d, coeff x d = 0 ∧ coeff c d = 1 ∧
    ∀ j, coeff (R j) d = if takeAt j k then 1 else 0

theorem linear (u : Col → Z) (d : Col → Direction) (s : Finset Col) :
    ∃ e, ∀ c : Cipher, coeff c e = ∑ k ∈ s, u k * coeff c (d k) := by
  induction s using Finset.induction with
  | empty => exact ⟨0,by simp [Minor.zero]⟩
  | @insert k s hk ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨History.adjust e (d k) (u k),fun c => ?_⟩
    rw [History.linear,he,Finset.sum_insert hk,add_comm]

variable {x c : Cipher} {R : Col → Cipher}

theorem directions (h : probes x c R) (i : Step) :
    ∃ e, coeff x e = 0 ∧ coeff c e = 16^i.val ∧
      ∀ j, coeff (R j) e = if chosen i = j then 1 else 0 := by
  choose d hd using h
  obtain ⟨e,he⟩ := linear (entry i) d Finset.univ
  refine ⟨e,?_,?_,fun j => ?_⟩
  · rw [he]
    exact Finset.sum_eq_zero fun k _ => by rw [(hd k).1,mul_zero]
  · rw [he,←amount]
    exact Finset.sum_congr rfl fun k _ => by rw [(hd k).2.1,mul_one]
  rw [he,←inverse i j]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hd k).2.2 j,mul_ite,mul_one,mul_zero]

def locations (i : Step) := (chosen i).val + 1

def listed (L : HistoryLog) (x : Cipher) (R : Col → Cipher) :=
  L 0 = x ∧ ∀ j : Col, L (j.val+1) = R j

theorem ready {L : HistoryLog} (hl : listed L x R) (h : probes x c R) :
    Pinned.ready locations L 28 c := by
  choose D hd using directions h
  refine ⟨fun i => some (locations i),D,?_,?_,?_,?_,?_⟩
  · exact fun i _ he => ⟨i,Option.some.inj he⟩
  · intro i j a hi hj
    apply unique
    exact Fin.ext (Nat.succ.inj (Option.some.inj (hi.trans hj.symm)))
  · intro i j he
    rw [←Option.some.inj he]
    exact Nat.succ_lt_succ (chosen i).isLt
  · rintro i (_|j) hj
    · simp only [hl.1,(hd i).1,locations,Option.some.injEq,Nat.succ_ne_zero,ite_false]
    let l := (⟨j,Nat.lt_of_succ_lt_succ hj⟩ : Col)
    rw [hl.2 l,(hd i).2.2]
    simp only [locations,Option.some.injEq,Nat.succ.injEq,Fin.ext_iff,l]
  intro i
  exact ⟨1,isUnit_one,by rw [(hd i).2.1,mul_one]⟩

theorem dependent {L : HistoryLog} (hl : listed L x R) (h : span c R)
    (d : Direction) (hs : Nibble.silent L 28 d) : coeff c d = 0 := by
  rw [h]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [←hl.2 j,hs _ (Nat.succ_lt_succ j.isLt),mul_zero]
end Circuit.Panel
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSChronologyRank
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Chronology
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
def fits (n k : ℕ) (p : Op) := p.1 < n+1+k ∧ p.2 < n+1+k

def bounded (n : ℕ) : List Op → Prop
  | [] => True
  | p::ps => fits n ps.length p ∧ bounded n ps

theorem same (n k : ℕ) (p q : Op) (hp : fits n k p) (hq : fits n k q)
    (h : edge n k p = edge n k q) : p = q ∨ p = q.swap := by
  have project (u : Op) (hu : fits n k u) :
      Program.relative (n+1) k (edge n k u) = u ∨ Program.relative (n+1) k (edge n k u) = u.swap := by
    unfold edge ordered
    split <;> simp [Program.relative,inverse _ _ _ hu.1,inverse _ _ _ hu.2]
    exact Or.inr rfl
  have he := project p hp
  rw [h] at he
  rcases he with h₁|h₁ <;> rcases project q hq with h₂|h₂
  · exact .inl (h₁.symm.trans h₂)
  · exact .inr (h₁.symm.trans h₂)
  · exact .inr (by rw [←h₂,h₁,Prod.swap_swap])
  · exact .inl (by simpa using congrArg Prod.swap (h₁.symm.trans h₂))

theorem positive (n : ℕ) (os : List Op) (p : Op)
    (h : edge n os.length p ∈ graph n os) : 0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨hu,hv⟩ := graph_ok _ _ _ h
  have hi : number n os.length p.1 + 1 < n+1+os.length ∧
      number n os.length p.2 + 1 < n+1+os.length := by
    have hh := lt_of_le_of_lt (Nat.succ_le_succ hu) hv
    by_cases h₀ : number n os.length p.1 < number n os.length p.2
    · rw [edge,ordered,ite_eq_left h₀] at hv hh
      exact ⟨hh,hv⟩
    rw [edge,ordered,ite_eq_right h₀] at hv hh
    exact ⟨hv,hh⟩
  cases os with
  | nil => contradiction
  | cons o os =>
    rw [List.length_cons] at hi
    constructor
    · by_contra! ht
      rw [show p.1 = 0 by omega,number] at hi
      omega
    by_contra! ht
    rw [show p.2 = 0 by omega,number] at hi
    omega

theorem fresh (n : ℕ) (os : List Op) (p : Op) (hs : bounded n os) (hp : fits n os.length p)
    (h : Cone.find os p = none) : edge n os.length p ∉ graph n os := by
  induction os generalizing p with
  | nil => simp [graph]
  | cons o os ih =>
    intro he
    obtain ⟨a,b⟩ := p
    have hj := positive _ _ _ he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 from hj.1.ne')
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 from hj.2.ne')
    rw [Cone.find] at h
    split at h
    · contradiction
    next hn =>
      have hv : fits n os.length (i,j) := by
        simp only [fits,List.length_cons] at hp ⊢
        omega
      change edge n os.length (i,j) ∈ edge n os.length o :: graph n os at he
      rcases List.mem_cons.mp he with he|he
      · exact hn (same _ _ _ _ hs.1 hv he.symm)
      exact ih (i,j) hs.2 hv (Option.map_eq_none_iff.mp h) he
end Circuit.Chronology
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

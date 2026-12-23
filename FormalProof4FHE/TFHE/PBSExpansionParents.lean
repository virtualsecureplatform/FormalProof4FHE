module
public import FormalProof4FHE.TFHE.PBSExpansionSyntax
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

def below (x y : Term n) := left y = x ∨ right y = x

instance decBelow : Decidable (below x y) := by unfold below;infer_instance

def raw (t x : Term n) := (nodes t).filter fun y => decide (below x y)
def count (t x : Term n) := (nodes t).count x

theorem internal (hx : x ∈ nodes t) : 0 < depth x := by
  induction t with
  | wireIn => contradiction
  | nandNode a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|h|h
    · exact Nat.zero_lt_succ _
    · exact ha h
    exact hb h

theorem descent (hy : 0 < depth y) (hx : below x y) : depth x < depth y := by
  cases y with
  | wireIn => contradiction
  | nandNode a b =>
    simp only [below,left,right] at hx
    rw [depth]
    rcases hx with rfl|rfl <;> omega

theorem children (hx : 0 < depth x) (hy : y ∈ nodes t) (h : below x y) :
    x ∈ nodes t := by
  induction t with
  | wireIn => contradiction
  | nandNode a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hy ⊢
    rcases hy with rfl|h₁|h₂
    · rcases h with h|h
      · change a = x at h
        subst a
        right;left;cases x
        · contradiction
        exact List.mem_cons_self
      change b = x at h
      subst b
      right;right;cases x
      · contradiction
      exact List.mem_cons_self
    · exact .inr (.inl (ha h₁))
    exact .inr (.inr (hb h₂))

theorem normalized_node (ht : normalized t) (hx : x ∈ nodes t) :
    make (left x) (right x) = x := by
  induction t with
  | wireIn => contradiction
  | nandNode a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hx
    rcases hx with rfl|h|h
    · exact ht.1
    · exact ha ht.2.1 h
    exact hb ht.2.2 h

theorem parent (hx : x ∈ nodes t) :
    x = t ∨ ∃ y ∈ nodes t, below x y := by
  induction t with
  | wireIn => contradiction
  | nandNode a b ha hb =>
    simp only [nodes,List.mem_cons,List.mem_append] at hx ⊢
    rcases hx with rfl|h|h
    · exact .inl rfl
    · rcases ha h with rfl|⟨y,hy,he⟩
      · exact .inr ⟨_,.inl rfl,.inl rfl⟩
      exact .inr ⟨y,.inr (.inl hy),he⟩
    rcases hb h with rfl|⟨y,hy,he⟩
    · exact .inr ⟨_,.inl rfl,.inr rfl⟩
    exact .inr ⟨y,.inr (.inr hy),he⟩
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

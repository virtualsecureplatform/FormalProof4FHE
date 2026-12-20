module
public import FormalProof4FHE.TFHE.PBSRootedStock
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
/-- A primary wire, or a NAND. Repeated subexpressions denote the
same ciphertext under the common evaluation key. -/
inductive Term (n : ℕ) where
  | wireIn : Fin (n+1) → Term n
  | nandNode : Term n → Term n → Term n
  deriving DecidableEq

open Term
variable {n : ℕ}

def pick (S : Set (Term n)) (h : S.Nonempty) := h.choose

/-- Use the same representative for either order of the input pair. -/
def make (x y : Term n) :=
  pick {nandNode x y,nandNode y x} ⟨nandNode x y,Set.mem_insert _ _⟩

theorem commute (x y : Term n) : make x y = make y x := by
  unfold make
  have he : ({nandNode x y,nandNode y x} : Set (Term n)) = {nandNode y x,nandNode x y} := Set.pair_comm _ _
  generalize_proofs h h'
  exact (show ∀ (s t : Set (Term n)) (h : s.Nonempty) (h' : t.Nonempty), s = t → pick s h = pick t h'
    from fun _ _ _ _ e => by cases e;rfl) _ _ _ _ he

theorem either (x y : Term n) : make x y = nandNode x y ∨ make x y = nandNode y x := by
  let S : Set (Term n) := {nandNode x y,nandNode y x}
  have h : S.Nonempty := ⟨nandNode x y,Set.mem_insert _ _⟩
  exact h.choose_spec

def left : Term n → Term n
  | wireIn i => wireIn i
  | nandNode x _ => x

def right : Term n → Term n
  | wireIn i => wireIn i
  | nandNode _ y => y

def depth : Term n → ℕ
  | wireIn _ => 0
  | nandNode x y => max (depth x) (depth y) + 1

def nodes : Term n → List (Term n)
  | wireIn _ => []
  | nandNode x y => nandNode x y :: (nodes x ++ nodes y)

def normalized : Term n → Prop
  | wireIn _ => True
  | nandNode x y => make x y = nandNode x y ∧ normalized x ∧ normalized y

theorem valid (x y : Term n) (hx : normalized x) (hy : normalized y) :
    normalized (make x y) := by
  rcases either x y with h|h
  · rw [h];exact ⟨h,hx,hy⟩
  rw [h];exact ⟨(commute y x).trans h,hy,hx⟩

theorem scale (x y : Term n) : depth (make x y) = max (depth x) (depth y)+1 := by
  rcases either x y with h|h <;> rw [h,depth]
  rw [max_comm]

theorem size (t : Term n) : (nodes t).length + 1 ≤ 2^depth t := by
  induction t with
  | wireIn => simp [nodes,depth]
  | nandNode x y hx hy =>
    have hl := hx.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left (depth x) (depth y)))
    have hr := hy.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right (depth x) (depth y)))
    rw [nodes,List.length_cons,List.length_append,depth,pow_succ]
    omega

def expr (n : ℕ) (os : List Op) := Cone.eval make (fun j => wireIn (Fin.ofNat (n+1) j)) os

theorem shape (n : ℕ) (os : List Op) (i : ℕ) :
    normalized (expr n os i) ∧ depth (expr n os i) = Layer.depth os i := by
  induction os generalizing i with
  | nil => exact ⟨trivial,rfl⟩
  | cons o ps ih =>
    cases i with
    | zero =>
      change normalized (make (expr n ps o.1) (expr n ps o.2)) ∧
        depth (make (expr n ps o.1) (expr n ps o.2)) = max (Layer.depth ps o.1) (Layer.depth ps o.2) + 1
      exact ⟨valid _ _ (ih _).1 (ih _).1,by rw [scale,(ih _).2,(ih _).2]⟩
    | succ i => exact ih i
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

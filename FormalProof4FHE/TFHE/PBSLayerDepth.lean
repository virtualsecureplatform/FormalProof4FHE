module
public import FormalProof4FHE.TFHE.PBSLayerArm
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Layer
open Double Triple.Dormant

open Shared.Circuit (push)

def depth : List Op → ℕ → ℕ
  | [] => fun _ => 0
  | o::os => push (max (depth os o.1) (depth os o.2) + 1) (depth os)

def shallow (os : List Op) (o : Op) : Prop := depth os o.1 ≤ 1 ∧ depth os o.2 ≤ 1

def twoLayers : List Op → Prop
  | [] => True
  | o::os => twoLayers os ∧ shallow os o

instance check (os : List Op) : Decidable (twoLayers os) := by
  induction os with
  | nil => exact isTrue trivial
  | cons o os ih =>
    rw [twoLayers,shallow]
    exact instDecidableAnd

theorem depth_iff (os : List Op) : twoLayers os ↔ ∀ i, depth os i ≤ 2 := by
  induction os with
  | nil => simp [twoLayers,depth]
  | cons o os ih =>
    rw [twoLayers,ih]
    constructor
    · rintro ⟨h,ha,hb⟩ (_|i)
      · change max (depth os o.1) (depth os o.2)+1 ≤ 2
        omega
      exact h i
    intro h
    have hh : max (depth os o.1) (depth os o.2)+1 ≤ 2 := h 0
    exact ⟨fun i => h (i+1),by omega,by omega⟩

variable {n : ℕ} (bits : Fin (n+1) → Bool)

theorem ground (os : List Op) (i : ℕ) (hi : depth os i = 0) :
    ∃ a, ∀ (k : Secret) (m : Inputs (n+1)),
      tree (Circuit.inputs bits k m) os i = build bits (.input a) (secret k) m := by
  induction os generalizing i with
  | nil => exact ⟨Fin.ofNat (n+1) i, fun _ _ => rfl⟩
  | cons o os ih =>
    cases i with
    | zero => exact False.elim ((Nat.succ_ne_zero _) hi)
    | succ i => exact ih i hi

theorem present (os : List Op) (i : ℕ) (hi : depth os i ≤ 1) :
    ∃ a, ∀ (k : Secret) (m : Inputs (n+1)),
      tree (Circuit.inputs bits k m) os i = build bits a (secret k) m := by
  induction os generalizing i with
  | nil => exact ⟨.input (Fin.ofNat (n+1) i),fun _ _ => rfl⟩
  | cons o os ih =>
    cases i with
    | zero =>
      change max (depth os o.1) (depth os o.2) + 1 ≤ 1 at hi
      obtain ⟨a,ha⟩ := ground bits os o.1 (by omega)
      obtain ⟨b,hb⟩ := ground bits os o.2 (by omega)
      refine ⟨.primary (a,b),fun k m => ?_⟩
      rw [tree,push,ha,hb]
      rfl
    | succ i => exact ih i hi

variable (rows : RowLaws stock) (t : Twiddles)
def failedHere (os : List Op) (o : Op) (v : Batch (n+1)) :=
  ¬ exceptional v.1 ∧ Aggregate.fault (secret v.1) t (Shared.Circuit.source bits)
    (Circuit.inputs bits v.1 v.2.1) os o v.2.2

theorem here (os : List Op) (o : Op) (h : shallow os o) :
    (stockLaw rows (n+1)).real (Set.ofPred (failedHere bits t os o)) ≤ 81/2^51 := by
  obtain ⟨a,ha⟩ := present bits os o.1 h.1
  obtain ⟨b,hb⟩ := present bits os o.2 h.2
  let f := Shared.Circuit.source bits
  refine (measureReal_mono ?_).trans (arms rows t bits a b (logic f os o.1) (logic f os o.2))
  intro v hv
  have he := hv.2
  unfold Aggregate.fault ok Aggregate.good at he
  rw [eval_tree,eval_tree,eval_tree,tree,push,ha,hb] at he
  exact ⟨hv.1,he⟩

end Circuit.Layer
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

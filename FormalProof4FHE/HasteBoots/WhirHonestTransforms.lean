module
public import FormalProof4FHE.HasteBoots.WhirVirtualNTT
public import FormalProof4FHE.HasteBoots.WhirJointWeights

@[expose] public section
/-! Apply the forward transform to source rows before computing the
query lanes. The reader applies its transpose to the weights. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestTransforms
open WhirGoldFour (K)
open NativeFields (Goldilocks)
open WhirVirtualNTT (Slot weights block forward)
open ConcreteNTTGoldTable (Table newTable)
open WhirBooleanRows (dot)
open WhirPulled (lift)
open Finset
noncomputable section

theorem blocks (l n : ℕ) (f : ℕ → K) :
    ∑ i ∈ range (2^l * n), f i =
      ∑ b ∈ range n, ∑ i : Slot l, f (2^l * b + i.val) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]

def Adjoint (tr : (ℕ → K) → ℕ → K) (f : (ℕ → Goldilocks) → ℕ → Goldilocks) :=
  ∀ v w, dot 18 (lift ∘ v) (tr w) = dot 18 (lift ∘ f v) w

theorem plain : Adjoint id id := fun _ _ => rfl

variable (l : ℕ) (t : Table) (v : ℕ → Goldilocks)

def transform (a : ℕ) : Goldilocks :=
  let i : Slot l := ⟨a % 2^l,Nat.mod_lt _ (by positivity)⟩
  ∑ j : Slot l, v (2^l * (a / 2^l) + j.val) *
    NTTButterfly.nodes l (t.root.val : Goldilocks) i ^ j.val

theorem transformed (b : ℕ) :
    block l (lift ∘ transform l t v) b = forward t (block l (lift ∘ v) b) := by
  funext i
  have pos : 0 < 2^l := by positivity
  simp only [block,Function.comp_apply,transform,Nat.mul_add_div pos,
    Nat.div_eq_of_lt i.isLt,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt,
    forward,WhirVirtualNTT.node,Fin.eta,map_sum,map_mul,map_pow]

theorem ntt (built : newTable l = .created t) (fits : l ≤ 18) :
    Adjoint (weights (some (2^l))) (transform l t) := by
  intro u w
  have size : 2^18 = 2^l * 2^(18-l) := by rw [← pow_add,Nat.add_sub_of_le fits]
  unfold dot
  rw [size,blocks,blocks]
  apply sum_congr rfl
  intro b _
  change (∑ i : Slot l, block l (lift ∘ u) b i * block l (weights (some (2^l)) w) b i) =
    ∑ i : Slot l, block l (lift ∘ transform l t u) b i * block l w b i
  rw [WhirVirtualNTT.at_block built,transformed,WhirVirtualNTT.adjoint]

inductive Mode where
  | direct
  | transformed (log : ℕ) (table : Table) (built : newTable log = .created table)
      (fits : log ≤ 18)

def Mode.apply : Mode → (ℕ → Goldilocks) → ℕ → Goldilocks
  | .direct => id
  | .transformed n table _ _ => transform n table

def Mode.reader : Mode → (ℕ → K) → ℕ → K
  | .direct => id
  | .transformed n _ _ _ => weights (some (2^n))

theorem correct (m : Mode) : Adjoint m.reader m.apply := by
  cases m with
  | direct => exact plain
  | transformed n table built fits => exact ntt n table built fits

end
end FormalProof4FHE.HasteBoots.WhirHonestTransforms

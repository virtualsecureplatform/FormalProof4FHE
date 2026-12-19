module
public import FormalProof4FHE.HasteBoots.WhirHonestChainWriter

@[expose] public section
/-! Storage of the registered GKR tree when the highest source bit
selects two identical tables. The bit is still present in the transcript. -/
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionTree
open WhirGoldFour (K)
open WhirGateSteps (Msg)
open WhirGateCubic (Vec bits cut Low)
open WhirGateMask (Cube point)
open WhirLookupRegistration (Setup)
open WhirTopFraction (Row)
open WhirGkrRewind (Level Table parent tree node halves)
open FlatMatrixFold (index index_succ_val)
open ExtensionQuery (evaluate)
noncomputable section

variable {k : ℕ} {s : Setup}

def Same (a b : MatrixFold.Cube (k+1)) :=
  (index _ a).val % 2^k = (index _ b).val % 2^k

def Copies (t : Level s (k+1)) :=
  ∀ r l a b, Same a b → t r l a = t r l b

theorem sameNext {a b : MatrixFold.Cube (k+1)} (h : Same a b) (bit : Bool) :
    Same (k := k+1) (bit,a) (bit,b) := by
  unfold Same
  rw [index_succ_val,index_succ_val]
  have eq : (index _ a).val ≡ (index _ b).val [MOD 2^k] := h
  have step := (eq.mul_left' 2).add_right (if bit then 1 else 0)
  rw [← pow_succ'] at step
  exact step

theorem copiesParent (t : Level s (k+1+1)) (h : Copies t) : Copies (parent t) := by
  intro r l a b eq
  unfold parent
  exact congrArg (fun v => node v l) (funext fun i => h _ _ _ _ (sameNext eq _))

theorem copiesTree (v : Level s (s.layers+1)) (h : Copies v) (j : ℕ) (le : j ≤ s.layers) :
    Copies (tree v j le) := by
  induction le using Nat.decreasingInduction with
  | self => rwa [WhirGkrRewind.root_leaf]
  | of_succ j lt ih =>
    rw [WhirGkrRewind.branch (j := ⟨j,lt⟩)]
    exact copiesParent _ ih

theorem evaluateCopies (t : Table (k+1)) (h : ∀ a b, Same a b → t a = t b)
    (x y : Vec (k+1)) (eq : ∀ i : Fin (k+1), i.val < k → x i = y i) :
    evaluate _ x t = evaluate _ y t := by
  induction k with
  | zero =>
    have e := h (false,()) (true,()) (by simp [Same,Nat.mod_one])
    simp only [evaluate,e]
    ring
  | succ k ih =>
    rw [evaluate]
    conv_rhs => rw [evaluate]
    rw [eq 0 (by simp)]
    apply ih
    · intro a b ab
      rw [h _ _ (sameNext ab false),h _ _ (sameNext ab true)]
    · intro i lt
      exact eq i.succ (by simpa)

theorem halvesCopies (t : Level s (k+1+1)) (h : Copies t) (r : Row s)
    (x y : Vec (k+1)) (eq : ∀ i : Fin (k+1), i.val < k → x i = y i) :
    halves t r x = halves t r y := by
  have e (l : Fin 2) (b : Bool) :
      evaluate _ x (fun u => t r l (b,u)) = evaluate _ y (fun u => t r l (b,u)) :=
    evaluateCopies _ (fun _ _ ab => h _ _ _ _ (sameNext ab _)) x y eq
  simp only [halves,e]

theorem bitsIndex (a : MatrixFold.Cube k) :
    WhirGkrRewind.bits k a = bits k (index k a).val := by
  induction k with
  | zero => exact funext fun i => Fin.elim0 i
  | succ k ih =>
    obtain ⟨b,u⟩ := a
    funext i
    rw [index_succ_val]
    refine Fin.cases ?_ (fun j => ?_) i
    · change finTwoEquiv (finTwoEquiv.symm b) = Nat.testBit _ 0
      cases b <;> simp [Nat.testBit_zero]
    · change WhirGkrRewind.bits k u j = Nat.testBit _ (j.val+1)
      rw [ih,← Nat.testBit_div_two,Nat.mul_add_div (by decide)]
      cases b <;> simp [bits]

def address (k j : ℕ) := (WhirGkrRewind.bits k).symm (bits k j)

theorem addressIndex {j : ℕ} (lt : j < 2^k) : (index k (address k j)).val = j := by
  apply WhirGateCubic.inject _ _ (index k (address k j)).isLt lt
  rw [← bitsIndex,address,Equiv.apply_symm_apply]

theorem childAddress (j : ℕ) (b : Bool) :
    address (k+1) (2*j + if b then 1 else 0) = (b,address k j) := by
  apply (WhirGkrRewind.bits (k+1)).injective
  simp only [address,Equiv.apply_symm_apply]
  funext i
  refine Fin.cases ?_ (fun l => ?_) i
  · change Nat.testBit _ 0 = finTwoEquiv (finTwoEquiv.symm b)
    cases b <;> simp [Nat.testBit_zero]
  · change Nat.testBit _ (l.val+1) = WhirGkrRewind.bits k _ l
    rw [Equiv.apply_symm_apply,← Nat.testBit_div_two,Nat.mul_add_div (by decide)]
    cases b <;> simp [bits]

def atRow (t : Level s (k+1)) (r : Row s) (j : ℕ) : Msg :=
  ![t r 0 (false,address k j),t r 0 (true,address k j),
    t r 1 (false,address k j),t r 1 (true,address k j)]

def siblings (u v : Fin 2 → K) : Msg := ![u 0,v 0,u 1,v 1]

theorem ascend (t : Level s (k+1+1)) (r : Row s) (j : ℕ) :
    atRow (parent t) r j =
      siblings (node (atRow t r (2*j))) (node (atRow t r (2*j+1))) := by
  have lo : address (k+1) (2*j) = (false,address k j) := childAddress j false
  have hi : address (k+1) (2*j+1) = (true,address k j) := childAddress j true
  rw [atRow,atRow,atRow,lo,hi]
  funext i
  fin_cases i <;> rfl

theorem root (t : Level s 2) (h : Copies t) (r : Row s) :
    halves (parent t) r Fin.elim0 =
      siblings (node (atRow t r 0)) (node (atRow t r 0)) := by
  have same (l : Fin 2) (b : Bool) : t r l (b,true,()) = t r l (b,false,()) := by
    apply h
    exact sameNext (by simp [Same,Nat.mod_one]) b
  have a : address 1 0 = (false,()) := by
    rw [show 0 = 2*0 + if false then 1 else 0 from rfl,childAddress]
    rfl
  simp only [atRow,a,halves,evaluate,parent]
  funext i
  fin_cases i <;> simp only [siblings,node,Matrix.cons_val_zero,Matrix.cons_val_one,
    same] <;> rfl

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionTree

import FormalProof4FHE.LWE.GSWOneCircularReorderCircuit

/-! # Shared Boolean circuits with a depth bound for a selected sum bit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.Shallow
open Finset
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

/-! ## Simultaneous bounds on the size and depth of a shared Boolean circuit -/

section
variable {X : Type} {S T U : Signals X} {a b d e m n h : ℕ}

/-- Cost counts all gates. Depth counts both branches of a parallel composition
at their common upper bound, and adds along a series composition. -/
inductive Program {X : Type} : Signals X → Signals X → ℕ → ℕ → Prop
  | base {S T : Signals X} {a : ℕ} (h : Builds S T a) : Program S T a a
  | parallel {S T U : Signals X} {a b h : ℕ} :
      Program S T a h → Program S U b h → Program S (T ∪ U) (a+b) h
  | series {S T U : Signals X} {a b d e : ℕ} :
      Program S T a d → Program T U b e → Program S U (a+b) (d+e)
  | budget {S T : Signals X} {a b d e : ℕ} :
      Program S T a d → a ≤ b → d ≤ e → Program S T b e

theorem builds (p : Program S T a d) : Builds S T a := by
  induction p with
  | base h => exact h
  | parallel _ _ i j => exact .parallel i j
  | series _ _ i j => exact .series i j
  | budget _ h _ i => exact .budget i h

theorem wire {f : X → Bool} (hf : f ∈ S) : Program S {f} 0 0 := .base (single hf)

theorem constant (S : Signals X) (b : Bool) : Program S {fun _ ↦ b} 0 0 :=
  .base (.constant _ _)

theorem widen (p : Program S T a d) (h : d ≤ e) : Program S T a e :=
  p.budget le_rfl h

theorem combine {f g : X → Bool} (hf : Program S {f} a d)
    (hg : Program S {g} b d) (m : Bool → Bool → Bool) :
    Program S {fun x ↦ m (f x) (g x)} (a+b+1) (d+1) :=
  (hf.parallel hg).series (.base (.gate (Or.inl rfl) (Or.inr rfl) m))

theorem join {f g : X → Bool} (hf : Program S {f} a d)
    (hg : Program S {g} b e) (m : Bool → Bool → Bool) :
    Program S {fun x ↦ m (f x) (g x)} (a+b+1) (max d e+1) :=
  combine (widen hf (le_max_left _ _)) (widen hg (le_max_right _ _)) m

theorem bank {I : Type} [Fintype I] (f : I → X → Bool)
    (hf : ∀ i, Program S {f i} a d) :
    Program S (Set.range f) (Fintype.card I * a) d := by
  classical
  suffices ∀ t : Finset I, Program S (f '' (t : Set I)) (t.card*a) d by
    simpa using this univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Set.image_empty,card_empty,zero_mul]
    exact widen (.base (.wires (Set.empty_subset _))) (Nat.zero_le _)
  | @insert i t hi ih =>
    rw [Finset.coe_insert,Set.image_insert_eq,card_insert_of_notMem hi,
      Nat.succ_mul,add_comm]
    exact (hf i).parallel ih

end

/-! ## A carry tree using three shorter segments in parallel -/

section
variable {X : Type} {S T U : Signals X} {a b d e m n h : ℕ}
variable {w : ℕ}
local notation "Vec" => X → BitVec w

theorem mux {f g p : X → Bool} (hf : Program S {f} a d)
    (hg : Program S {g} b d) (hp : Program S {p} m d) :
    Program S {fun x ↦ if f x then g x else p x} (a+b+m+3) (d+3) := by
  let Y : Signals X := {f} ∪ {g} ∪ {p}
  have h₁ : Builds Y {fun x ↦ f x && g x} 1 :=
    .gate (Or.inl (Or.inl rfl)) (Or.inl (Or.inr rfl)) (· && ·)
  have h₂ : Builds Y {fun x ↦ !(f x) && p x} 1 :=
    .gate (Or.inl (Or.inl rfl)) (Or.inr rfl) (fun a b ↦ !a && b)
  have h₃ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.combine h₁ h₂ (· || ·)
  have he (x) : (f x && g x || !(f x) && p x) = if f x then g x else p x := by
    cases f x <;> simp
  simp only [he] at h₃
  exact ((hf.parallel hg).parallel hp).series (.base h₃)

def segment (x y : BitVec w) (c : Bool) (a : ℕ) : ℕ → Bool
  | 0 => c
  | m+1 => Bool.atLeastTwo (x.getLsbD (a+m)) (y.getLsbD (a+m)) (segment x y c a m)

theorem segment_add (x y : BitVec w) (c : Bool) (a m n : ℕ) :
    segment x y c a (m+n) = segment x y (segment x y c a m) (a+m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc,segment,segment,ih,Nat.add_assoc a]

theorem segment_eq (x y : BitVec w) (i : ℕ) :
    BitVec.carry i x y false = segment x y false 0 i := by
  induction i with
  | zero => rw [BitVec.carry_zero,segment]
  | succ i ih => rw [BitVec.carry_succ,ih,segment,zero_add]

def Present (S : Signals X) (f : Vec) :=
  ∀ i < w, (fun x ↦ (f x).getLsbD i) ∈ S

theorem segment_size {f g : Vec} (hf : Present S f) (hg : Present S g)
    (c : Bool) (ho : a+n ≤ w) (hn : n ≤ 2^h) :
    Program S {fun x ↦ segment (f x) (g x) c a n} (3*4^h) (1+3*h) := by
  induction h generalizing c a n with
  | zero =>
    have H : n = 0 ∨ n = 1 := by rw [pow_zero] at hn; omega
    rcases H with rfl | rfl
    · exact (constant S c).budget (by norm_num) (by norm_num)
    have h₀ := combine (wire (hf a ho)) (wire (hg a ho)) (fun x y ↦ Bool.atLeastTwo x y c)
    exact h₀.budget (by norm_num) (by norm_num)
  | succ h ih =>
    let l := n/2
    let r := n-l
    have hr : l+r = n := Nat.add_sub_of_le (Nat.div_le_self _ _)
    rw [pow_succ] at hn
    have h₁ := ih c (a := a) (n := l) (by omega) (by unfold l; omega)
    have h₂ := fun b ↦ ih b (a := a+l) (n := r) (by omega) (by unfold r l; omega)
    have h₃ := mux h₁ (h₂ true) (h₂ false)
    have he (x) : segment (f x) (g x) c a n =
        if segment (f x) (g x) c a l then segment (f x) (g x) true (a+l) r
        else segment (f x) (g x) false (a+l) r := by
      conv_lhs => rw [← hr,segment_add]
      cases segment (f x) (g x) c a l <;> rfl
    simp only [he]
    refine h₃.budget ?_ (by omega)
    rw [pow_succ]
    have : 0 < (4:ℕ)^h := by positivity
    omega

theorem bit {f g : Vec} (hf : Present S f) (hg : Present S g)
    (i : ℕ) (hi : i < w) (hw : w ≤ 2^h) :
    Program S {fun x ↦ (f x + g x).getLsbD i} (3*4^h+2) (3+3*h) := by
  have hp := segment_size hf hg false (a := 0) (n := i) (by omega) (hi.le.trans hw)
  have h₁ := join (wire (hg i hi)) hp (· ^^ ·)
  have h₂ := join (wire (hf i hi)) h₁ (· ^^ ·)
  simp only [BitVec.getLsbD_add hi,segment_eq]
  exact h₂.budget (by omega) (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.Shallow

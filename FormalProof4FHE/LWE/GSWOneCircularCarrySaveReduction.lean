import Mathlib.Data.BitVec
import FormalProof4FHE.LWE.GSWOneCircularShallowDecision

/-! # A logarithmic-depth circuit for a selected bit of a sum -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CarrySave
open Finset
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Shallow (Program Present)

/-! ## Compressing three binary words to two without propagating carries -/

section
variable {w : ℕ}

def low (x y z : BitVec w) := x ^^^ y ^^^ z

def high (x y z : BitVec w) :=
  ((x &&& y) ||| ((x ^^^ y) &&& z)) <<< 1

theorem two (x y : BitVec w) :
    x + y = (x ^^^ y) + ((x &&& y) + (x &&& y)) := by
  have hx : (x &&& ~~~y) + (x &&& y) = x := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_not,decide_eq_true hi,BitVec.getLsbD_or,BitVec.getLsbD_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  have hy : (~~~x &&& y) + (x &&& y) = y := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_not,decide_eq_true hi,BitVec.getLsbD_or,BitVec.getLsbD_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  have hz : (x &&& ~~~y) + (~~~x &&& y) = x ^^^ y := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.getLsbD_not,decide_eq_true hi,BitVec.getLsbD_or,
        BitVec.getLsbD_xor,BitVec.getLsbD_and]
      cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  rw [← hz]
  conv_lhs =>
    lhs
    rw [← hx]
  conv_lhs =>
    rhs
    rw [← hy]
  ac_rfl

theorem double (x : BitVec w) : x <<< 1 = x+x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft,BitVec.toNat_add,Nat.shiftLeft_eq,pow_one,mul_two]

theorem compress (x y z : BitVec w) :
    low x y z + high x y z = x + y + z := by
  have h : (x &&& y) &&& ((x ^^^ y) &&& z) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor,BitVec.getLsbD_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> simp
  unfold low high
  rw [double,← BitVec.add_eq_or_of_and_eq_zero _ _ h,two x y,add_right_comm _ _ z,
    two (x ^^^ y) z]
  ac_rfl

end

/-! ## All bit positions of a carry-save adder run in parallel -/

section
variable {X : Type} {S T U : Signals X} {a b d e m n h : ℕ}
variable {w : ℕ}
local notation "Vec" => X → BitVec w

def wires (f : Vec) : Signals X :=
  Set.range (fun i : Fin w ↦ fun x ↦ (f x).getLsbD i.val)

theorem ready {f : Vec} : Present S f ↔ wires f ⊆ S := by
  constructor
  · rintro hf _ ⟨i,rfl⟩
    exact hf _ i.isLt
  · intro hf i hi
    exact hf ⟨⟨i,hi⟩,rfl⟩

theorem allBits (f : Vec)
    (p : ∀ i < w, Program S {fun x ↦ (f x).getLsbD i} a d) :
    Program S (wires f) (w*a) d := by
  simpa only [wires,Fintype.card_fin] using Shallow.bank
    (fun i : Fin w ↦ fun x ↦ (f x).getLsbD i.val) (fun i ↦ p i.val i.isLt)

theorem zero (S : Signals X) :
    Program S (wires (fun _ ↦ (0 : BitVec w))) 0 0 := by
  rw [← Nat.mul_zero w]
  refine allBits _ (fun i _ ↦ ?_)
  exact Shallow.constant S ((0 : BitVec w).getLsbD i)

theorem save {f g p : Vec} (hf : Present S f) (hg : Present S g)
    (hp : Present S p) :
    Program S (S ∪ wires (fun x ↦ low (f x) (g x) (p x)) ∪
      wires (fun x ↦ high (f x) (g x) (p x))) (6*w) 3 := by
  have hl : Program S (wires (fun x ↦ low (f x) (g x) (p x))) (w*2) 3 := by
    refine allBits _ (fun i hi ↦ ?_)
    simp only [low,BitVec.getLsbD_xor]
    have h := Shallow.join (Shallow.wire (hf i hi)) (Shallow.wire (hg i hi)) (· ^^ ·)
    exact (Shallow.join h (Shallow.wire (hp i hi)) (· ^^ ·)).budget (by decide) (by decide)
  have hr : Program S (wires (fun x ↦ high (f x) (g x) (p x))) (w*4) 3 := by
    refine allBits _ (fun i hi ↦ ?_)
    simp only [high,BitVec.getLsbD_shiftLeft,decide_eq_true hi]
    by_cases he : i < 1
    · simp only [decide_eq_true he,Bool.not_true,Bool.and_false,Bool.false_and]
      exact (Shallow.constant S false).budget (by decide) (by decide)
    simp only [decide_eq_false he,Bool.not_false,Bool.true_and,
      BitVec.getLsbD_or,BitVec.getLsbD_xor,BitVec.getLsbD_and]
    have hx := Shallow.wire (hf (i-1) (by omega))
    have hy := Shallow.wire (hg (i-1) (by omega))
    have hz := Shallow.wire (hp (i-1) (by omega))
    exact Shallow.join (Shallow.join hx hy (· && ·))
      (Shallow.join (Shallow.join hx hy (· ^^ ·)) hz (· && ·)) (· || ·)
  have hs : Program S S 0 3 := Shallow.widen (.base (.wires (Set.Subset.refl _))) (by decide)
  exact ((hs.parallel hl).parallel hr).budget (by omega) le_rfl

theorem four {f g p q : Vec} (hf : Present S f) (hg : Present S g)
    (hp : Present S p) (hq : Present S q) :
    ∃ (T : Signals X) (u v : Vec), Program S T (12*w) 6 ∧ Present T u ∧ Present T v ∧
      ∀ x, u x + v x = (f x + g x) + (p x + q x) := by
  let l := fun x ↦ low (f x) (g x) (p x)
  let r := fun x ↦ high (f x) (g x) (p x)
  let T := S ∪ wires l ∪ wires r
  have h₁ : Program S T (6*w) 3 := save hf hg hp
  have hl : Present T l := ready.mpr (fun _ h ↦ Or.inl (Or.inr h))
  have hr : Present T r := ready.mpr (fun _ h ↦ Or.inr h)
  have hq' : Present T q := fun i hi ↦ Or.inl (Or.inl (hq i hi))
  have h₂ := save hl hr hq'
  refine ⟨_,_,_,(h₁.series h₂).budget (by omega) le_rfl,
    ready.mpr (fun _ h ↦ Or.inl (Or.inr h)),ready.mpr (fun _ h ↦ Or.inr h),?_⟩
  intro x
  rw [compress]
  unfold l r
  rw [compress,add_assoc (f x + g x)]

end

/-! ## A balanced tree reduces any finite sum to its final two summands -/

section
variable {X : Type} {S T U : Signals X} {a b d e m n h : ℕ}
variable {w : ℕ}
local notation "Vec" => X → BitVec w

variable {ι : Type} (F : ι → X → BitVec w)

theorem sum (s : Finset ι) (hf : ∀ i ∈ s, Present S (F i))
    (hc : s.card ≤ 2^h) :
    ∃ (T : Signals X) (f g : Vec), Program S T (12*w*(2^h-1)) (6*h) ∧
      Present T f ∧ Present T g ∧ ∀ x, f x + g x = ∑ i ∈ s, F i x := by
  induction h generalizing s with
  | zero =>
    rw [pow_zero,Nat.sub_self,Nat.mul_zero,Nat.mul_zero]
    have h₀ : Program S (wires (fun _ ↦ (0 : BitVec w))) 0 0 := zero S
    rw [pow_zero] at hc
    rcases Nat.eq_zero_or_pos s.card with he|he
    · rw [Finset.card_eq_zero.mp he]
      refine ⟨_,fun _ ↦ 0,fun _ ↦ 0,h₀,ready.mpr (Set.Subset.refl _),
        ready.mpr (Set.Subset.refl _),?_⟩
      simp
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    have h₁ : Program S S 0 0 := .base (.wires (Set.Subset.refl _))
    refine ⟨_,F i,fun _ ↦ 0,h₁.parallel h₀,
      (fun j hj ↦ Or.inl (hf i (by simp) j hj)),ready.mpr (fun _ h ↦ Or.inr h),?_⟩
    simp
  | succ h ih =>
    obtain ⟨b,hb,hs⟩ := Finset.exists_subset_card_eq
      (show min (2^h) s.card ≤ s.card from min_le_right _ _)
    rw [pow_succ] at hc
    obtain ⟨T,f,g,ht,hf',hg,ha⟩ := ih (s \ b)
      (fun i hi ↦ hf i (Finset.mem_sdiff.mp hi).1)
      (by rw [Finset.card_sdiff_of_subset hb]; omega)
    obtain ⟨U,p,q,hu,hp,hq,hb'⟩ := ih b (fun i hi ↦ hf i (hb hi)) (by omega)
    have h₁ := ht.parallel hu
    obtain ⟨A,u,v,h₂,u',v',he⟩ := four (S := T ∪ U) (f := f) (g := g) (p := p) (q := q)
      (fun i hi ↦ Or.inl (hf' i hi)) (fun i hi ↦ Or.inl (hg i hi))
      (fun i hi ↦ Or.inr (hp i hi)) (fun i hi ↦ Or.inr (hq i hi))
    refine ⟨_,_,_,(h₁.series h₂).budget ?_ (by omega),u',v',?_⟩
    · rw [pow_succ]
      have hpos : 0 < (2:ℕ)^h := by positivity
      rw [show 2^h*2-1 = (2^h-1)+(2^h-1)+1 by omega,mul_add,mul_add,mul_one]
    intro x
    rw [he,ha,hb',Finset.sum_sdiff hb]

theorem bit (s : Finset ι) (hf : ∀ i ∈ s, Present S (F i))
    (hc : s.card ≤ 2^h) (hw : w ≤ 2^h) (j : ℕ) (hj : j < w) :
    Program S {fun x ↦ (∑ i ∈ s, F i x).getLsbD j}
      (12*w*(2^h-1)+(3*4^h+2)) (9*h+3) := by
  obtain ⟨T,f,g,h₁,hf,hg,he⟩ := sum F s hf hc
  have h₂ := Shallow.bit hf hg j hj hw
  simp only [he] at h₂
  exact (h₁.series h₂).budget le_rfl (by omega)

end

end FormalProof4FHE.LWE.GSWOneCircular.CarrySave

import FormalProof4FHE.LWE.GSWOneCircularGroupPadPrice

/-! # Adaptive XOR questions on the original bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupPad
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SparseClique (shift)

open NativeXor (bit)

open Tangent.Clique.Direct

open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open GroupedLWE (Unary)
open IntervalCover.Circuit.Gates
open StoredParity.Circuit.Correction.Worst.Padding

/-! ## Pair questions in the original coordinates -/

section
variable {n r : ℕ}

/-- A constant, a bit, or a complemented bit. -/
def Bit (f : Bits n → Bool) :=
  (∃ b, ∀ x, f x = b) ∨ ∃ i b, ∀ x, f x = (x i ^^ b)

def Map (H : Bits n → Bits r) := ∀ i, Bit (fun s ↦ H s i)

theorem compose {f : Bits r → Bool} (h : Bit f) {H : Bits n → Bits r} (hh : Map H) :
    Bit (f ∘ H) := by
  rcases h with ⟨b,hb⟩|⟨i,b,hb⟩
  · exact Or.inl ⟨b,fun s ↦ hb _⟩
  rcases hh i with ⟨c,hc⟩|⟨j,c,hc⟩
  · exact Or.inl ⟨c ^^ b,fun s ↦ (hb _).trans (congrArg (· ^^ b) (hc s))⟩
  exact Or.inr ⟨j,c ^^ b,fun s ↦ by
    rw [Function.comp_apply,hb,show H s i = _ from hc s,Bool.xor_assoc]⟩

theorem single (i : Fin n) : Bit (fun s : Bits n ↦ s i) :=
  Or.inr ⟨i,false,fun _ ↦ by simp⟩

theorem constant (n : ℕ) (b : Bool) : Bit (fun _ : Bits n ↦ b) :=
  Or.inl ⟨b,fun _ ↦ rfl⟩

theorem unary {f : Bits n → Bool} (h : Bit f) : Unary (fun s (_ : Fin 1) ↦ f s) := by
  intro j
  rcases h with ⟨c,hc⟩|⟨i,c,hc⟩
  · exact Or.inl ⟨c,hc⟩
  exact Or.inr ⟨i,(· ^^ c),hc⟩
local notation "E" => Fin n ⊕ Fin 1 ≃ Fin (n+1)

def push (e : E) (f : Bits n → Bool) (y : Bits 1) :=
  insert e (fun s _ ↦ f s) y

theorem at_left (e : E) (f : Bits n → Bool) (y : Bits 1) (i : Fin n) (s : Bits n) :
    push e f y s (e (.inl i)) = s i := by
  simp [push,insert,Restriction.join]

theorem at_right (e : E) (f : Bits n → Bool) (y : Bits 1) (s : Bits n) :
    push e f y s (e (.inr 0)) = (f s ^^ y 0) := by
  simp [push,insert,Restriction.join,shift]

theorem pushed (e : E) {f : Bits n → Bool} (hf : Bit f) (y : Bits 1) : Map (push e f y) := by
  intro i
  obtain ⟨i,rfl⟩ := e.surjective i
  cases i with
  | inl j => simpa only [at_left] using single j
  | inr j =>
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp only [at_right]
    rcases hf with ⟨c,hc⟩|⟨u,c,hc⟩
    · exact Or.inl ⟨c ^^ y 0,fun s ↦ by simp only [hc]⟩
    exact Or.inr ⟨u,c ^^ y 0,fun s ↦ by simp only [hc,Bool.xor_assoc]⟩

def position (i : Fin (n+1)) : E :=
  finSumFinEquiv.trans (Equiv.swap (finSumFinEquiv (Sum.inr (0 : Fin 1))) i)

theorem last (i : Fin (n+1)) : position i (.inr 0) = i := by simp [position]

end

/-! ## Each pair question consumes at most one free bit -/

section
variable {n : ℕ}

def Resolves (F : Bits (n+1) → Bool) :=
  ∃ (e : Fin n ⊕ Fin 1 ≃ Fin (n+1)) (f : Bits n → Bool), Bit f ∧
    ∀ y, ∃ b, ∀ s, F (push e f y s) = b

theorem one (i : Fin (n+1)) (φ : Bool → Bool) :
    Resolves (fun s : Bits (n+1) ↦ φ (s i)) := by
  refine ⟨position i,fun _ ↦ false,constant _ _,fun y ↦
    ⟨φ (false ^^ y 0),fun s ↦ congrArg φ ?_⟩⟩
  simpa only [last] using at_right (position i) (fun _ ↦ false) y s

theorem two (i j : Fin (n+1)) (φ : Bool → Bool) :
    Resolves (fun s : Bits (n+1) ↦ φ (s i ^^ s j)) := by
  let e := position i
  have he : e (.inr 0) = i := last i
  obtain ⟨a,rfl⟩ := e.surjective j
  cases a with
  | inl u =>
    refine ⟨e,fun s ↦ s u,single _,fun y ↦ ⟨φ (y 0),fun s ↦ congrArg φ ?_⟩⟩
    have hh (f : Bits n → Bool) : push e f y s i = (f s ^^ y 0) := by
      simpa only [he] using at_right e f y s
    rw [hh,at_left]
    cases s u <;> cases y 0 <;> rfl
  | inr v =>
    have hv : v = 0 := Subsingleton.elim _ _
    subst v
    simp only [he,Bool.xor_self]
    exact ⟨e,fun _ ↦ false,constant _ _,fun _ ↦ ⟨φ false,fun _ ↦ rfl⟩⟩

theorem resolve {f g : Bits (n+1) → Bool} (hf : Bit f) (hg : Bit g) :
    Resolves (fun s ↦ f s ^^ g s) := by
  rcases hf with ⟨a,ha⟩|⟨i,a,ha⟩ <;> rcases hg with ⟨b,hb⟩|⟨j,b,hb⟩
  · simp only [ha,hb]
    exact ⟨finSumFinEquiv,fun _ ↦ false,constant _ _,fun _ ↦ ⟨_,fun _ ↦ rfl⟩⟩
  · simp only [ha,hb]
    exact one j (fun c ↦ a ^^ (c ^^ b))
  · simp only [ha,hb]
    exact one i (fun c ↦ (c ^^ a) ^^ b)
  · have he : (fun s ↦ f s ^^ g s) = fun s ↦ (s i ^^ s j) ^^ (a ^^ b) := by
      funext s
      rw [ha,hb,Bool.xor_assoc,Bool.xor_left_comm a,Bool.xor_assoc]
    rw [he]
    exact two i j (fun c ↦ c ^^ (a ^^ b))

end

/-! ## Compiling adaptive queries in the original variables -/

section
variable {n r l t d : ℕ} {α : Type}

/-- A decision tree on the original bits. Each node sees the XOR of two bits,
which may be constants or complemented. A leaf has an arbitrary output menu. -/
inductive Queries (l : ℕ) : ℕ → (Bits n → α) → Prop
  | stop {t : ℕ} {z : Bits n → α} (h : (Finset.univ.image z).card ≤ l) : Queries l t z
  | next {t : ℕ} {z : Bits n → α} {f g : Bits n → Bool} (hf : Bit f) (hg : Bit g)
      (C : Bool → Bits n → α) (h : ∀ s, z s = C (f s ^^ g s) s)
      (children : ∀ b, Queries l t (C b)) : Queries l (t+1) z

theorem decision {z : Bits n → α} (h : Queries l t z) {H : Bits r → Bits n}
    (hh : Map H) (ht : t + d ≤ r) : Plan d l (z ∘ H) := by
  induction h generalizing r with
  | stop hz =>
    refine finish (by omega) (le_trans (Finset.card_le_card ?_) hz)
    intro a ha
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  | @next t z f g hf hg C hz _ ih =>
    cases r with
    | zero => omega
    | succ r =>
      obtain ⟨e,v,hv,hb⟩ := resolve (compose hf hh) (compose hg hh)
      refine Plan.ask e (fun s _ ↦ v s) (by decide) (unary hv) fun y ↦ ?_
      obtain ⟨b,hb⟩ := hb y
      have he : z ∘ H ∘ push e v y = C b ∘ (H ∘ push e v y) := by
        funext s
        simp only [Function.comp_apply,hz]
        rw [show (f (H (push e v y s)) ^^ g (H (push e v y s))) = b from hb s]
      change Plan d l (z ∘ H ∘ push e v y)
      rw [he]
      exact ih b (fun i ↦ compose (hh i) (pushed e hv y)) (by omega)

theorem original {z : Bits n → α} (h : Queries l t z) (ht : t+d ≤ n) :
    Plan d l z :=
  decision h (H := id) (fun i ↦ single i) ht

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupPad

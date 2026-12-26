import FormalProof4FHE.LWE.GSWOneCircularNativeSplitHintSimulation

/-! # Polynomial circuits for the paired sample simulation -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open NativeCoupled (index mirror layout response sample common)
open NativeExtend (medium)
open NativeLinearHint (signals advantageAt reroll offset)
open Restriction (join Masks)
open Sketch (accept)
open BoundedMoment
open Extrapolate (score)

/-! ## Computing individual installed words with Boolean circuits -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "L" => (n+1)*m
local notation "Row" => Fin n
local notation "Col" => Fin m
local notation "I" => Fin ((n+1)*m)
local notation "Half" => Masks q d ((n+1)*m)
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

open GSWQuadraticPreimage (splitEquiv)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
variable {w : ℕ}
local notation "Input" => BatchTranscript (ZMod q) d (((n+1)*m)+((n+1)*m))
local notation "Src" => batch q d (((n+1)*m)+((n+1)*m)) w
local notation "S" => splitEquiv (ZMod q) d ((n+1)*m) ((n+1)*m)
local notation "C" => adder w

def adjusted (D : Updates) (x : Input) : Updates :=
  ((S x).1.1,(S x).2.1) - D

theorem left_word (hq : q = 2^w) (D : Updates) (u : Fin d) (j : I) :
    Has Src w (fun x ↦ (adjusted D x).1 u j) C := by
  change Has Src w (fun x ↦ x.1 u (Fin.castAdd L j) - D.1 u j) C
  simp only [sub_eq_add_neg]
  exact (plus hq (input.mask u (Fin.castAdd L j)) (constant (-D.1 u j))).budget (by omega)

theorem right_word (hq : q = 2^w) (D : Updates) (u : Fin d) (j : I) :
    Has Src w (fun x ↦ (adjusted D x).2 u j) C := by
  change Has Src w (fun x ↦ x.1 u (Fin.natAdd L j) - D.2 u j) C
  simp only [sub_eq_add_neg]
  exact (plus hq (input.mask u (Fin.natAdd L j)) (constant (-D.2 u j))).budget (by omega)

theorem top_word (D : Updates) (i : Row) (c : Col)
    (f : (Updates) → Half)
    (hf : ∀ u j, Has Src w (fun x ↦ f (adjusted D x) u j) C) :
    Has Src w (fun x ↦ atTopRow e (f (adjusted D x)) i c) C := by
  cases hi : e.symm i with
  | inl u =>
    simp only [atTopRow,Matrix.of_apply,hi,Sum.elim_inl]
    exact hf _ _
  | inr v =>
    simp only [atTopRow,Matrix.of_apply,hi,Sum.elim_inr]
    exact (constant _).budget (Nat.zero_le _)

theorem cell_word (hq : q = 2^w) (D : Updates) (i j : Row) (c : Col) :
    Has Src w (fun x ↦ cell e pick (adjusted D x) i j c) C := by
  cases hj : e.symm j <;> cases hi : e.symm i <;> simp only [cell,hj,hi]
  · cases pick c <;> simp only [Bool.false_eq_true,ite_true,ite_false]
    · exact right_word hq _ _ _
    exact left_word hq _ _ _
  · exact left_word hq _ _ _
  · exact right_word hq _ _ _
  exact (constant _).budget (Nat.zero_le _)

end

/-! ## Polynomial gates for both correlated public masks -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "Row" => Fin n
local notation "I" => Fin ((n+1)*m)
local notation "Box" => Fin n → Masks q n m
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m

open GSWQuadraticPreimage (splitEquiv)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
variable {w : ℕ}
local notation "Input" => BatchTranscript (ZMod q) d (((n+1)*m)+((n+1)*m))
local notation "Src" => batch q d (((n+1)*m)+((n+1)*m)) w
local notation "S" => splitEquiv (ZMod q) d ((n+1)*m) ((n+1)*m)
local notation "C" => adder w

def installed (E : Box) (D : Parts) (x : Input) : Parts :=
  install e pick E D ((S x).1.1,(S x).2.1)

theorem masks_left (hq : q = 2^w) (E : Box) (D : Parts) (i : Row) (j : I) :
    Has Src w (fun x ↦ leftMask (installed e pick E D x) i j) (3*C) := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp only [leftMask,layout,NativeCoupled.entry,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,Option.elim_none]
    exact (plus hq (constant (D.1 i c))
      (top_word e (gather e E D) i c Prod.fst (left_word hq _))).budget (by omega)
  | some r =>
    simp only [leftMask,layout,NativeCoupled.entry,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,Option.elim_some]
    exact (plus hq (constant (D.2.1 r i c))
      (cell_word e pick hq (gather e E D) r i c)).budget (by omega)

theorem masks_right (hq : q = 2^w) (E : Box) (D : Parts) (i : Row) (j : I) :
    Has Src w (fun x ↦ rightMask E (installed e pick E D x) i j) (3*C) := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp only [rightMask,layout,NativeCoupled.entry,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,Option.elim_none]
    exact (plus hq (constant (D.2.2 i c))
      (top_word e (gather e E D) i c Prod.snd (right_word hq _))).budget (by omega)
  | some r =>
    simp only [rightMask,layout,NativeCoupled.entry,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,Option.elim_some,mirror]
    exact (plus hq (plus hq (constant (D.2.1 i r c))
      (cell_word e pick hq (gather e E D) i r c)) (constant (E r i c))).budget (by omega)

end

/-! ## A polynomial test on a single ordinary binary LWE transcript -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "R" => ZMod q
local notation "L" => (n+1)*m
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Errors" => Fin ((n+1)*m) → ZMod q
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m

open GSWQuadraticPreimage (splitEquiv)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
variable {w : ℕ}
local notation "Input" => BatchTranscript (ZMod q) d (((n+1)*m)+((n+1)*m))
local notation "Src" => batch q d (((n+1)*m)+((n+1)*m)) w
local notation "Dst" => NativeCoupled.joint (batch q n ((n+1)*m) w)
local notation "S" => splitEquiv (ZMod q) d ((n+1)*m) ((n+1)*m)
local notation "C" => adder w

def price (n w : ℕ) := 3*adder w+n*(3*adder w+adder w)+adder w

theorem full (hq : q = 2^w) (r : Bits h) (X : Input → Wide) (Y : Input → (Errors))
    (hx : ∀ i j, Has Src w (fun x ↦ X x i j) (3*C))
    (hy : ∀ j, Has Src w (fun x ↦ Y x j) 0) :
    BatchSize Src w (fun x ↦ complete e r (X x) (Y x)) (price n w) := by
  constructor
  · exact fun i j ↦ (hx i j).budget (by unfold price; omega)
  intro j
  let F := fun (i : Fin h) (x : Input) ↦ (binaryEmbed r i : R) * X x (e (.inr i)) j
  have hf (i : Fin h) : Has Src w (F i) (3*C) := by
    cases hr : r i
    · simp only [F,binaryEmbed,hr,Bool.false_eq_true,ite_false,zero_mul]
      exact (constant 0).budget (Nat.zero_le _)
    simpa only [F,binaryEmbed,hr,ite_true,one_mul] using! hx (e (.inr i)) j
  have hs := plus hq (hy j)
    (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq F hf Finset.univ)
  rw [Finset.card_univ,Fintype.card_fin] at hs
  have hh : d+h = n := by simpa using Fintype.card_congr e
  have ht := Nat.mul_le_mul_right (3*C+C) (show h ≤ n by omega)
  exact hs.budget (by unfold price; omega)

def cost (n m w : ℕ) := (n+1)*((n+1)*m)*w*price n w

theorem compiled (hq : q = 2^w) (E : Box) (D : Parts) (r : Bits h)
    (F : Reader) {b : ℕ} (hf : Mixture Dst F b) :
    Mixture Src (observe e pick E D r F) (cost n m w + cost n m w + b) := by
  let A := fun x : Input ↦ leftMask (installed e pick E D x)
  let B := fun x : Input ↦ rightMask E (installed e pick E D x)
  have hl := full e hq r A (fun x ↦ (S x).1.2) (masks_left e pick hq E D)
    (fun j ↦ input.body (Fin.castAdd L j))
  have hr := full e hq r B (fun x ↦ (S x).2.2) (masks_right e pick hq E D)
    (fun j ↦ input.body (Fin.natAdd L j))
  exact NativeCoupled.compose _ (NativeCoupled.pair _ _ (bundle hl) (bundle hr)) hf

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint

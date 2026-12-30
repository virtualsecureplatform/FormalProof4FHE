import FormalProof4FHE.LWE.GSWOneCircularReindexedBlockSecurity

/-! # Adaptive partitions of a binary key -/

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

/-! ## Adaptive disclosure of bits and pairwise relations -/

section
variable {n r : ℕ} {α : Type}

def shift (a : Bits r) : Bits r ≃ Bits r where
  toFun z i := a i ^^ z i
  invFun z i := a i ^^ z i
  left_inv z := funext fun i ↦ by simp
  right_inv z := funext fun i ↦ by simp

def insert (e : Fin n ⊕ Fin r ≃ Fin (n+r)) (f : Bits n → Bits r) (y : Bits r) (s : Bits n) :=
  Restriction.join e Bool (s,shift (f s) y)

theorem average (e : Fin n ⊕ Fin r ≃ Fin (n+r)) (f : Bits n → Bits r)
    (H : Bits (n+r) → ℝ) :
    (𝔼 s, H s) = 𝔼 y, 𝔼 s, H (insert e f y s) := by
  let E := (Equiv.prodShear (Equiv.refl (Bits n)) (fun x ↦ shift (f x))).trans
    (Restriction.join e Bool)
  symm
  rw [Finset.expect_comm]
  refine (NativePad.avg_prod (X := Bits n) (Y := Bits r) (fun t ↦ H (E t))).symm.trans ?_
  exact Fintype.expect_equiv E _ _ (fun _ ↦ rfl)

theorem toggle {f : Bits n → Bits r} (hf : Unary f) (y : Bits r) :
    Unary (fun s ↦ shift (f s) y) := by
  intro i
  rcases hf i with ⟨b,h⟩ | ⟨j,φ,h⟩
  · exact Or.inl ⟨b ^^ y i,fun s ↦ by simp [shift,h]⟩
  exact Or.inr ⟨j,fun b ↦ φ b ^^ y i,fun s ↦ by simp [shift,h]⟩

/-- A branch can ask for an entire block of bits, each optionally XORed with
one remaining bit. At a leaf the output can still depend on the free bits
through any function with at most l distinct values. -/
inductive Plan (d l : ℕ) : {m : ℕ} → (Bits m → α) → Prop
  | leaf {z : Bits d → α} (h : (Finset.univ.image z).card ≤ l) : Plan d l z
  | ask {u v : ℕ} {z : Bits (u+v) → α} (e : Fin u ⊕ Fin v ≃ Fin (u+v))
      (f : Bits u → Bits v) (hv : 0 < v) (hf : Unary f) (children : ∀ y, Plan d l (z ∘ insert e f y)) :
      Plan d l z

theorem bound {d l : ℕ} {z : Bits n → α} (h : Plan d l z) : d ≤ n := by
  induction h with
  | leaf => exact le_rfl
  | @ask u v _ _ _ _ _ _ ih => exact (ih (fun _ ↦ false)).trans (Nat.le_add_right u v)

theorem transform {d l : ℕ} {z : Bits n → α} {β : Type} (g : α → β)
    (h : Plan d l z) : Plan d l (g ∘ z) := by
  induction h with
  | leaf hh =>
    apply Plan.leaf
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans hh
  | ask e f hv hf _ ih => exact Plan.ask e f hv hf ih

end

/-! ## Retaining any smaller number of free coordinates -/

section
variable {n d u l : ℕ} {α : Type}

theorem finish (hd : d ≤ n) {z : Bits n → α} (h : (Finset.univ.image z).card ≤ l) :
    Plan d l z := by
  rcases hd.eq_or_lt with rfl|ht
  · exact Plan.leaf h
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le ht.le
  refine Plan.ask finSumFinEquiv (fun _ _ ↦ false) (by omega)
    (fun _ ↦ Or.inl ⟨false,fun _ ↦ rfl⟩) fun y ↦ Plan.leaf ?_
  refine le_trans (Finset.card_le_card ?_) h
  intro a ha
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩

theorem thin (hd : u ≤ d) {z : Bits n → α} (h : Plan d l z) : Plan u l z := by
  induction h with
  | leaf ht => exact finish hd ht
  | ask e f hv hf _ ih => exact Plan.ask e f hv hf ih

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupPad

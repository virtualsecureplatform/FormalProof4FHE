import FormalProof4FHE.LWE.GSWOneCircularNativeLinearHintEquivalence

/-! # Joint public masks with a choice of response block in each column -/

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

/-! ## Which responses may be used on the two sides -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "L" => (n+1)*m
local notation "Col" => Fin m
local notation "I" => Fin ((n+1)*m)
local notation "Box" => Fin n → Masks q n m
local notation "Wide" => Masks q n ((n+1)*m)
local notation "Half" => Masks q d ((n+1)*m)
local notation "Raw" => BatchTranscript (ZMod q) n ((n+1)*m)
local notation "Reader" => BatchTranscript (ZMod q) n ((n+1)*m) ×
  BatchTranscript (ZMod q) n ((n+1)*m) → ProbComp Bool
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m

/-- In every column both top responses and all responses outside
the block are available. The remaining responses use the chosen side. -/
def live (b : Bool) (j : I) : Prop :=
  let p := (index n m).symm j
  match p.1 with
  | none => True
  | some r => Sum.elim (fun _ ↦ pick p.2 = b) (fun _ ↦ True) (e.symm r)

theorem top (b : Bool) (c : Col) : live e pick b (index n m (none,c)) := by
  simp [live]

theorem inside (b : Bool) (i : Fin d) (c : Col) :
    live e pick b (index n m (some (e (.inl i)),c)) ↔ pick c = b := by
  simp [live]

theorem outside (b : Bool) (i : Fin h) (c : Col) :
    live e pick b (index n m (some (e (.inr i)),c)) := by
  simp [live]

def same (b : Bool) (X Y : Raw) : Prop :=
  X.1 = Y.1 ∧ ∀ j, live e pick b j → X.2 j = Y.2 j

def Reads (F : Reader) : Prop :=
  ∀ X Y X' Y', same e pick true X X' → same e pick false Y Y' →
    accept (F (X,Y)) = accept (F (X',Y'))

def leftMask (D : Parts) : Wide := layout (D.1,D.2.1)
def rightMask (E : Box) (D : Parts) : Wide := layout (D.2.2,mirror E D.2.1)

def inner (X : Wide) : Half := Matrix.of fun i ↦ X (e (.inl i))
def outer (X : Wide) : Masks q h L := Matrix.of fun i ↦ X (e (.inr i))

theorem split (X : Wide) (s : Bits d) (r : Bits h) :
    binaryEmbed (join e Bool (s,r)) ᵥ* X =
      binaryEmbed s ᵥ* inner e X + binaryEmbed r ᵥ* outer e X := by
  have hx : Restriction.masks e (inner e X,outer e X) = X :=
    (Restriction.masks e).apply_symm_apply X
  simpa only [hx] using Restriction.joined e s r (inner e X) (outer e X)

end

/-! ## Putting two independent sets of LWE masks into the paired masks -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "R" => ZMod q
local notation "Row" => Fin n
local notation "Col" => Fin m
local notation "Mask" => Masks q n m
local notation "Box" => Fin n → Masks q n m
local notation "Half" => Masks q d ((n+1)*m)
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

def atTopRow (X : Half) : Mask :=
  Matrix.of fun i c ↦ Sum.elim (fun u ↦ X u (index n m (none,c))) (fun _ ↦ 0) (e.symm i)

/-- This assigns each common cell once, even when the observer inspects
all exterior responses on both sides. -/
def cell (U : Updates) (r i : Row) (c : Col) : R :=
  match e.symm i,e.symm r with
  | .inl u,.inl v =>
    if pick c then U.1 u (index n m (some r,c)) else U.2 v (index n m (some i,c))
  | .inl u,.inr _ => U.1 u (index n m (some r,c))
  | .inr _,.inl v => U.2 v (index n m (some i,c))
  | .inr _,.inr _ => 0

def scatter (U : Updates) : Parts :=
  (atTopRow e U.1,(fun r ↦ Matrix.of (cell e pick U r)),atTopRow e U.2)

def gather (E : Box) (D : Parts) : Updates :=
  (inner e (leftMask D),inner e (rightMask E D))

def install (E : Box) (D : Parts) (U : Updates) : Parts :=
  D + scatter e pick (U - gather e E D)

theorem install_uniform [NeZero q] (E : Box) (F : (Parts) → ℝ) :
    (𝔼 D, 𝔼 U, F (install e pick E D U)) = 𝔼 D, F D := by
  trans 𝔼 D : (Parts), 𝔼 U, F (D + scatter e pick U)
  · refine Finset.expect_congr rfl fun D _ ↦ ?_
    exact Fintype.expect_equiv (Equiv.subRight (gather e E D)) _ _ fun _ ↦ rfl
  rw [Finset.expect_comm]
  conv_rhs => rw [← Finset.expect_const (ι := (Updates)) Finset.univ_nonempty (𝔼 D, F D)]
  exact Finset.expect_congr rfl fun U _ ↦
    Fintype.expect_equiv (Equiv.addRight (scatter e pick U)) _ _ fun _ ↦ rfl

theorem entry_left (U : Updates) (r : Row) (c : Col) (i : Fin d)
    (hl : live e pick true (index n m (some r,c))) :
    cell e pick U r (e (.inl i)) c = U.1 i (index n m (some r,c)) := by
  obtain ⟨u,rfl⟩ := e.surjective r
  cases u with
  | inl j => simp [cell,(inside e pick _ j c).mp hl]
  | inr j => simp [cell]

theorem entry_right (U : Updates) (r : Row) (c : Col) (i : Fin d)
    (hl : live e pick false (index n m (some r,c))) :
    cell e pick U (e (.inl i)) r c = U.2 i (index n m (some r,c)) := by
  obtain ⟨u,rfl⟩ := e.surjective r
  cases u with
  | inl j => simp [cell,(inside e pick _ j c).mp hl]
  | inr j => simp [cell]

end

/-! ## The installed coefficients on both sides -/

section

variable {n m d h q : ℕ}
variable (e : Fin d ⊕ Fin h ≃ Fin n) (pick : Fin m → Bool)
local notation "I" => Fin ((n+1)*m)
local notation "Box" => Fin n → Masks q n m
local notation "Parts" => Masks q n m × (Fin n → Masks q n m) × Masks q n m
local notation "Updates" => Masks q d ((n+1)*m) × Masks q d ((n+1)*m)

theorem installed_left (E : Box) (D : Parts) (U : Updates)
    (i : Fin d) (j : I) (hl : live e pick true j) :
    inner e (leftMask (install e pick E D U)) i j = U.1 i j := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp [inner,leftMask,layout,NativeCoupled.entry,install,scatter,atTopRow,gather]
  | some r =>
    simp only [inner,leftMask,layout,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,NativeCoupled.entry,Option.elim_some,install,
      Prod.snd_add,Prod.fst_add,Pi.add_apply,Matrix.add_apply,scatter,entry_left _ _ _ _ _ _ hl]
    simp [gather,inner,leftMask,layout,NativeCoupled.entry]

theorem installed_right (E : Box) (D : Parts) (U : Updates)
    (i : Fin d) (j : I) (hl : live e pick false j) :
    inner e (rightMask E (install e pick E D U)) i j = U.2 i j := by
  obtain ⟨⟨r,c⟩,rfl⟩ := (index n m).surjective j
  cases r with
  | none =>
    simp [inner,rightMask,layout,NativeCoupled.entry,install,scatter,atTopRow,gather]
  | some r =>
    simp only [inner,rightMask,layout,Matrix.of_apply,Equiv.coe_fn_mk,
      Equiv.symm_apply_apply,NativeCoupled.entry,Option.elim_some,mirror]
    change D.2.1 (e (.inl i)) r c + cell e pick (U - gather e E D) (e (.inl i)) r c +
      E r (e (.inl i)) c = _
    rw [entry_right _ _ _ _ _ _ hl]
    simp [gather,inner,rightMask,layout,NativeCoupled.entry,mirror]
    abel

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeSplitHint

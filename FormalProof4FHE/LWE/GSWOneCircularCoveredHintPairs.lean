import FormalProof4FHE.LWE.GSWOneCircularCoveredHintMasks
import FormalProof4FHE.LWE.GSWOneCircularChoiceTableFormula

/-! # Restoring the shifts on all exterior pairs -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.CoveredHint
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open PrecisionGates (twoWidths twoWidths_fits)
open AlternatingHint (hint answer)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open GSWQuadraticPreimage (splitEquiv)

open AnchoredHint (attachOne deltaAtKey layout nativeRange free lifted)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

/-! ## Moving each change to an endpoint fixed on the cell -/

section

variable {p d : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "I" => Fin (d+1)
local notation "C" => Triangle.Index (d+1)
local notation "Mask" => Recycle.Table (Recycle.Vec p (d+1)) (Nat.choose (d+1) 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "Cells" => Finset (Fin d)
local notation "Plan" => Oriented.Plan (d+1)

def inside (U : Cells) : I → Bool := Fin.cases false (fun i ↦ decide (i ∈ U))

def internal (U : Cells) (c : C) :=
  inside U (Half.pair c).1 && inside U (Half.pair c).2

def orient (U : Cells) : Plan := fun c ↦ inside U (Half.pair c).2

def part (a : ℕ) (U : Cells) (s : Bits d) (o : Plan) : Mask :=
  fun c ↦ if internal U c then 0 else
    ((2 : P)^a) • MaskLift.linear (p := p) (attachOne s) o c

theorem exterior {U : Cells} {s t : Bits d} (ha : Apart U s t) (i : I)
    (hi : inside U i = false) : attachOne t i = attachOne s i := by
  cases i using Fin.cases with
  | zero => simp [attachOne]
  | succ j =>
    simp [inside] at hi
    simpa only [attachOne,Fin.cons_succ] using ha j hi

theorem owner {U : Cells} {c : C} (he : internal U c = false) :
    inside U (Oriented.owner (orient U) c) = false := by
  unfold internal at he
  cases h : inside U (Half.pair c).2 <;> simp_all [Oriented.owner,orient]

omit [NeZero p] in
theorem frozen (a : ℕ) {U : Cells} {s t : Bits d} (ha : Apart U s t) :
    part (p := p) a U t (orient U) = part a U s (orient U) := by
  funext c
  cases he : internal U c with
  | true => simp [part,he]
  | false =>
    have h := exterior ha _ (owner he)
    funext i
    simp [part,he,MaskLift.linear,binaryEmbed,h]

omit [NeZero p] in
theorem align (a : ℕ) (U : Cells) (s : Bits d) (o q : Plan) :
    (bits s) ᵥ* rows (part a U s o) = (bits s) ᵥ* rows (part a U s q) := by
  funext c
  have hu (A : Mask) (i : I) : rows A i c = A c i := rfl
  have h (o : Plan) := MaskLift.linear_fits (p := p) (attachOne s) o c
  cases he : internal U c <;> simp only [vecMul,dotProduct,hu,part,he,Bool.false_eq_true,
    ite_false,ite_true,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_left_comm _ ((2:P)^a),← Finset.mul_sum,h]

theorem outside (i : I) : inside ∅ i = false := by
  cases i using Fin.cases <;> simp [inside]

omit [NeZero p] in
theorem empty (a : ℕ) (s : Bits d) (o : Plan) :
    part (p := p) a ∅ s o = ((2:P)^a) • MaskLift.linear (attachOne s) o := by
  funext c
  simp [part,internal,outside]

end

/-! ## Secure comparisons with every exterior change in place -/

section

variable (k : ℕ)
local notation "idx" => atRoot k
local notation "b" => width (atRoot k) - 2 * scale k
local notation "B" => NativeTriangle.Table (layout nativeRange) k
local notation "Ks" => Bits (free nativeRange k)
local notation "Test" => NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "Wire" => SplitSeed.signals (layout nativeRange) k
local notation "x" s:arg => lifted nativeRange k s
local notation "fixed" s:arg tag:arg t:arg =>
  AlternatingHint.fixed (layout nativeRange) k (lifted nativeRange k s) tag t
local notation "cell" => Finset (Fin (free nativeRange k))
local notation "cells" => Bits (free nativeRange k) → Finset (Fin (free nativeRange k))
local notation "all" => Bits (free nativeRange k) → NativeTriangle.Table (layout nativeRange) k ×
  NativeTriangle.Table (layout nativeRange) k → ProbComp Bool
local notation "V" => TableSeed.Masks (layout nativeRange) k

def selected (U : cell) (s : Ks) : V :=
  part b U s (fun _ ↦ false)

/-- One bound for all choices of the cells and their exterior-dependent tests. -/
theorem partial_bound {P : Polynomial ℕ} {j : ℕ} {ε : ℝ} (hk : idx ≤ k)
    (hs : Supports k ((budget P).eval k) j ε)
    (U : cells) (hu : Consistent U) (ht : ∀ s, twoWidths idx ≤ (U s).card)
    (F : all) (hf : Few U F j)
    (hd : ∀ s, Mixture Wire (F s) (P.eval k)) :
    (𝔼 s, |change k s (selected k (U s) s) (F s)|) ≤ ε := by
  let G : Ks → V := fun s ↦ part b (U s) s (orient (U s))
  have hg (s t) (ha : Apart (U s) s t) : G t = G s := by
    dsimp only [G]
    rw [hu _ _ ha]
    exact frozen _ ha
  exact modeled k (P := P) hk hs U hu ht _ G _ (together U hf hg) hd
    (fun s ↦ align _ _ s _ _)

theorem complete (s : Ks) (t : Bool) (F : Test) :
    score (fixed s true t) F = score (fixed s false t) (onRight (selected k ∅ s) F) := by
  have step (R : AlternatingHint.Source (layout nativeRange) k) (e : V) (Y : B) :
      F (Y,hint b (fun _ ↦ false) R (x s) e true) =
        onRight (selected k ∅ s) F (Y,hint b (fun _ ↦ false) R (x s) e false) := by
    simp only [AlternatingHint.hint,AlternatingHint.increment,onRight,selected,empty]
    rfl
  cases t <;> simp only [score,AlternatingHint.fixed,ite_true,Bool.false_eq_true,ite_false,
    bind_assoc,LawfulMonad.pure_bind,step]

end

/-! ## Counting the internal pairs -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin (d+1)
local notation "C" => Triangle.Index (d+1)
local notation "Cells" => Finset (Fin d)

theorem membership (U : Cells) (i : I) :
    inside U i = true ↔ i ∈ U.map (Fin.succEmb d) := by
  cases i using Fin.cases <;> simp [inside,Finset.mem_map]

theorem count (U : Cells) :
    (Finset.univ.filter (fun c ↦ internal U c = true)).card = U.card.choose 2 := by
  let A := U.map (Fin.succEmb d)
  let f := A.orderEmbOfFin (show A.card = U.card by rw [Finset.card_map])
  have hr : Set.range f = ↑A := Finset.range_orderEmbOfFin _ _
  have hm : Finset.univ.filter (fun c ↦ internal U c = true) =
      Finset.univ.image (ChoiceTable.along f) := by
    ext c
    obtain ⟨i,j,h,rfl⟩ := Triangle.covers c
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,internal,Half.pair_rank,
      Bool.and_eq_true,membership,Finset.mem_image]
    constructor
    · rintro ⟨hi,hj⟩
      obtain ⟨u,rfl⟩ := show i ∈ Set.range f from hr.symm ▸ hi
      obtain ⟨v,rfl⟩ := show j ∈ Set.range f from hr.symm ▸ hj
      exact ⟨_,ChoiceTable.along_rank f u v (f.lt_iff_lt.mp h)⟩
    · rintro ⟨t,he⟩
      obtain ⟨u,v,z,rfl⟩ := Triangle.covers t
      rw [ChoiceTable.along_rank] at he
      obtain ⟨rfl,rfl⟩ := Triangle.unique _ _ he
      exact ⟨Finset.orderEmbOfFin_mem _ _ u,Finset.orderEmbOfFin_mem _ _ v⟩
  rw [hm,Finset.card_image_of_injective _ (ChoiceTable.one _),Finset.card_univ]
  exact Fintype.card_fin _

omit [NeZero p] in
theorem untouched (a : ℕ) (U : Cells) (s : Bits d) (c : C) (i : I)
    (hi : internal U c = false ∨ i ≠ (Half.pair c).1) :
    part (p := p) a U s (fun _ ↦ false) c i = part a ∅ s (fun _ ↦ false) c i := by
  rw [empty]
  rcases hi with he|he
  · simp [part,he]
  cases ht : internal U c <;> simp [part,ht,MaskLift.linear,Oriented.other,he]

end

end FormalProof4FHE.LWE.GSWOneCircular.CoveredHint

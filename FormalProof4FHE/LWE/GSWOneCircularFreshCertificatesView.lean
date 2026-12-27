import FormalProof4FHE.LWE.GSWOneCircularStoredDifferencesSums

/-! # Exposing one extra reference for each selected pair -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.FreshCertificates
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open Extrapolate (score)

open StoredParity.Circuit.Correction
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open PairPacking (Meets)

open LocalChanges (Bound)
open PairMass (rounds)
open IntervalBits (band)
open BlockChance (Room)

open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open PairCertificates (Admits event tail)

open NativeHints (expose address address_pair reference baseLevel relevant)
open FreshBlockMean (shift move)
open BlockChance (block)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## The reference response on a pair in the fresh key -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "z" => (2 : ZMod (modulus k))

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => cutoff k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Edge" => Fin (dimension k) × Fin (dimension k)
local notation "scaleUp" => (2 : ZMod (modulus k))^(width k-cutoff k)

def same (v y : Y) := expose k Every y = expose k Every v

def detail (v : Y) (p : Edge) := v (reference k p.1 p.2)

theorem pair (H : SetK) (u : Table) (i j : Pos) (d : Level) :
    shift k H u (atPair i j d) =
      if Meets H (i,j) ∧ base ≤ d.val then z^d.val * u (min i j,max i j) else 0 := by
  unfold shift
  rw [address_pair]

theorem ref (H : SetK) (u : Table) (i j : Pos) :
    shift k H u (reference k i j) =
      if Meets H (i,j) then z^base * u (min i j,max i j) else 0 := by
  rcases le_total i j with h|h
  · unfold reference
    rw [min_eq_left h,max_eq_right h,pair]
    simp only [baseLevel,le_refl,and_true,min_eq_left h,max_eq_right h]
  unfold reference
  rw [min_eq_right h,max_eq_left h,pair]
  simp only [baseLevel,le_refl,and_true,min_comm j i,max_comm j i]
  have he : Meets H (j,i) ↔ Meets H (i,j) := by
    simp only [Meets,show j ≠ i ↔ i ≠ j from ne_comm]
    tauto
  simp only [he,min_eq_right h,max_eq_left h]

theorem scaled (H : SetK) (u : Table) (c : Col) : scaleUp * shift k H u c = 0 := by
  unfold shift
  cases address k c with
  | none => simp
  | some a =>
    obtain ⟨i,j,d⟩ := a
    dsimp only
    split
    · next h =>
      rw [show d.val = base + (d.val-base) from (Nat.add_sub_of_le h.2).symm,
        pow_add,← mul_assoc,← mul_assoc,NativeHints.scale_zero,zero_mul,zero_mul]
    rw [mul_zero]

theorem proportional (H : SetK) (u : Table) (i j : Pos) {d : Level} (hd : base ≤ d.val) :
    shift k H u (atPair i j d) = z^(d.val-base) * shift k H u (reference k i j) := by
  rw [ref,pair]
  simp only [hd,and_true,mul_ite,mul_zero,← mul_assoc,← pow_add,Nat.sub_add_cancel hd]

end

/-! ## All public, relative and low response data stay fixed -/

section

variable (k : ℕ)
local notation "Y" => Correction.Affine.Body k
local notation "Mask" => PlantedMasks.Mask k
local notation "O" => ViewObserver k
local notation "SetK" => Finset (Fin (dimension k))

local notation "Pos" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "out" => PairBalance.test k

local notation "atPair" i:arg u:arg d:arg => levelRow k (i,Fin.succ u) d
local notation "base" => cutoff k

local notation "Table" => Fin (dimension k) × Fin (dimension k) → ZMod (modulus k)

local notation "Every" => (Finset.univ : Finset (Fin (dimension k)))
local notation "Edge" => Fin (dimension k) × Fin (dimension k)

theorem hidden (H : SetK) (u : Table) :
    expose k Every (shift k H u) = 0 := by
  funext c
  refine NativePad.columns k (P := fun c ↦ expose k Every (shift k H u) c = 0) ?_ ?_ c
  · intro i
    rw [NativeHints.expose_public]
    simp [shift,NativeHints.address_public]
  intro i j d
  cases j using Fin.cases with
  | zero =>
    rw [NativeHints.expose_body]
    simp [shift,NativeHints.address_body]
  | succ j =>
    by_cases h : relevant k Every (i,j,d)
    · unfold expose
      rw [address_pair]
      simp only [ite_eq_left h]
      split
      · exact scaled k H u _
      rw [proportional k H u i j h.2.2.2,sub_self]
    have hh : ¬(Meets H (i,j) ∧ base ≤ d.val) :=
      fun g ↦ h ⟨Finset.mem_univ _,Finset.mem_univ _,g.1.2.2,g.2⟩
    rw [NativeHints.expose_other k Every _ i j d h,pair,ite_eq_right hh]

theorem admits (H : SetK) :
    Admits (same k) (detail k) (event H Table) (move k (block H)) := by
  refine ⟨fun _ ↦ rfl,?_,?_⟩
  · intro x y j
    rw [same,move,NativeHints.expose_add,hidden,add_zero]
    rfl
  intro y j p hp
  have hn : ¬Meets (block H j.1) p := fun h ↦ hp ⟨p,Finset.mem_singleton_self _,h⟩
  rw [detail,Pi.add_apply,move,ref,ite_eq_right hn,add_zero]
  rfl

theorem agreement {v w : Y} (he : same k v w) (i j : Pos)
    (ha : detail k w (i,j) = detail k v (i,j)) (d : Level) :
    w (atPair i j d) = v (atPair i j d) := by
  have h := congrFun he (atPair i j d)
  by_cases hr : relevant k Every (i,j,d)
  · have hh : w (reference k i j) = v (reference k i j) := ha
    unfold expose at h
    rw [address_pair] at h
    simp only [ite_eq_left hr] at h
    by_cases hz : atPair i j d = reference k i j
    · rw [hz,hh]
    erw [ite_eq_right hz,ite_eq_right hz,hh] at h
    exact sub_left_inj.mp h
  rw [NativeHints.expose_other k Every w i j d hr,NativeHints.expose_other k Every v i j d hr] at h
  exact h

theorem full {v w : Y} (he : same k v w) {V : Finset Edge}
    (ha : ∀ p ∈ V, detail k w p = detail k v p) : PairPaths.Same k V w v := by
  rintro ⟨i,j⟩ hp d
  have h := ha (i,j) hp
  have he' : detail k w (j,i) = detail k v (j,i) := by
    simpa only [detail,reference,min_comm j i,max_comm j i] using h
  exact ⟨agreement k he i j h d,agreement k he j i he' d⟩

def ReadsAll (r : ℕ) (D : O) :=
  ∀ (A : Mask) (v : Y), ∃ V : Finset Edge, V.card ≤ r ∧
    ∀ w : Y, same k v w → PairPaths.Same k V w v → out D (A,w) = out D (A,v)

def Certified (r : ℕ) (D : O) := StoredDifferences.Certified k (same k) (detail k) r D

def Mixed (r : ℕ) (δ : ℝ) (D : O) := StoredDifferences.Mixed k (same k) (detail k) r δ D

theorem certified {r : ℕ} {D : O} (hd : ReadsAll k r D) : Certified k r D := by
  apply StoredDifferences.certified
  intro A v
  obtain ⟨V,hv,hh⟩ := hd A v
  exact ⟨V,hv,fun w he ha ↦ hh w he (full k he ha)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.FreshCertificates

import FormalProof4FHE.LWE.GSWOneCircularOnePairPhaseDistribution

/-! # One public output suffices given an accuracy guarantee -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OnePairPhase
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)
open FreeSet (aux)

open IntervalOrdinary (ordinary)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalCover.Circuit.Gates.Decode (queryPoly query_eval)

open PhaseBatch (success)

/-! ## Reusing one circuit with only input and output wiring changes -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "I" => Fin (aux k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

def Cost (U : Map) (r : ℕ) :=
  (∀ i : I, Has W w (fun X ↦ (U X).1 i) r) ∧ Has W w (fun X ↦ (U X).2) r

theorem input (e : Equiv.Perm I) : Builds W (pull (change k e) W) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,j,r⟩,rfl⟩,rfl⟩
  exact ⟨(i.map e,j,r),by cases i <;> rfl⟩

theorem compose (e : Equiv.Perm I) {f : Tr → R} {r : ℕ} (hf : Has W w f r) :
    Has W w (fun X ↦ f (change k e X)) r := by
  have ht := (input k e).series (hf.subst (change k e))
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def,zero_add] using! ht

theorem gates {i j : I} (h : i < j) {U : Map} {r : ℕ} (hu : Cost k U r) :
    BatchSize W w (table k h U) r := by
  constructor
  · intro u c
    exact compose k (route h c) (hu.1 ((route h c).symm u))
  intro c
  exact compose k (route h c) hu.2

noncomputable def size (P : Polynomial ℕ) := queryPoly 0 * P

theorem work (r : ℕ) : (d+1)*n*w*r ≤ (queryPoly 0).eval k * r := by
  have hd := IntervalTriangle.room k
  have hn := IntervalOrdinary.length k
  have hw := (IntervalTriangle.widths k).2.2
  have ha : 0 < adder (width k) := by
    change 0 < (k+1)^2 * (4 * (k+1)^2 + 2)
    positivity
  rw [query_eval,IntervalCover.Circuit.Gates.Decode.queryCost,Polynomial.eval_zero,add_zero]
  refine Nat.mul_le_mul_right _ (le_trans ?_ (Nat.le_succ _))
  refine le_trans ?_ (Nat.le_mul_of_pos_right _ ha)
  gcongr

theorem build {i j : I} (h : i < j) {U : Map} (P : Polynomial ℕ) (hu : Cost k U (P.eval k)) :
    Builds W (pull (table k h U) W) ((size P).eval k) := by
  rw [size,Polynomial.eval_mul]
  exact (bundle (gates k h hu)).budget (work k _)

end

/-! ## A sufficient one-pair construction for full stored GSW security -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "I" => Fin (aux k)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

/-- A single public circuit on ordinary samples must output just one
mask and response. The target pair may depend on the parameter. -/
def Enough (r : ℕ) :=
  ∃ (i j : I) (U : Map), i < j ∧ Cost k U r ∧ (n:ℝ) * error k i j U ≤ 1/2

theorem witness (P : Polynomial ℕ) :
    ∃ V : Tr → Tr, Builds W (pull V W) ((size P).eval k) ∧
      (Enough k (P.eval k) → 1 ≤ (2:ℝ)*success k V) := by
  by_cases h : Enough k (P.eval k)
  · obtain ⟨i,j,U,hi,hu,he⟩ := h
    exact ⟨table k hi U,build k hi P hu,fun _ ↦ by linarith [union k hi U]⟩
  refine ⟨fun _ ↦ 0,?_,fun he ↦ False.elim (h he)⟩
  have ht : BatchSize W w (fun _ : Tr ↦ (0 : Tr)) (P.eval k) :=
    ⟨fun _ _ ↦ (constant 0).budget (Nat.zero_le _),
      fun _ ↦ (constant 0).budget (Nat.zero_le _)⟩
  rw [size,Polynomial.eval_mul]
  exact (bundle ht).budget (work k _)

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (P : Polynomial ℕ) (hs : ∀ᶠ i in atTop, Enough i (P.eval i)) :
    Operational.Reusable noise ∧ Full := by
  choose U hu hv using fun i ↦ witness i P
  refine PhaseBatch.family hl (U := U) (C := size P) hu ⟨2,?_⟩
  filter_upwards [hs] with i hi
  rw [Polynomial.eval_ofNat,Nat.cast_ofNat]
  exact hv i hi

end

end FormalProof4FHE.LWE.GSWOneCircular.OnePairPhase

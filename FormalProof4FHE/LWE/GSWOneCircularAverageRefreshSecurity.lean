import FormalProof4FHE.LWE.GSWOneCircularAverageRefreshRisk

/-! # A single fresh bit refresh test suffices for the full stored GSW game -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.AverageRefresh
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

open OnePairPhase (Cost)
open ExactFamily (limit)

open OnePairPhase (error)

open PublicRefresh (row put)

open SmudgedRow (bump moved)

open RefreshTrace (Slots output instruction program)

/-! ## Polynomial gate count with public offsets fixed -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Ω" => ZMod (2^(width (FreeSet.index k)-3))
local notation "Tape" => Fin (width (FreeSet.index k)/3) → ZMod (2^(width (FreeSet.index k)-3))

theorem add {Y V : Map} {r : ℕ} (hy : Cost k Y r) (hv : Cost k V 0) :
    Cost k (fun X ↦ Y X + V X) (r + adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  constructor
  · intro i
    simpa only [add_zero] using! plus hp (hy.1 i) (hv.1 i)
  simpa only [add_zero] using! plus hp hy.2 hv.2

theorem into (c l : Col) (u : Ω) :
    Cost k (fun X ↦ moved k (row k l X) u (row k c X)) (adder w + adder w) := by
  have hb : Cost k (fun _ ↦ bump k u) 0 :=
    ⟨fun i ↦ constant ((bump k u).1 i),constant ((bump k u).2)⟩
  have hs := add k (PublicRefresh.read_cost k c) (PublicRefresh.read_cost k l)
  rw [zero_add] at hs
  exact add k hs hb

noncomputable def work (P : Polynomial ℕ) := BinaryGate.work P + BinaryGate.work P

theorem budget (P : Polynomial ℕ) :
    (d+1)*n*w*(adder w + adder w) + P.eval k ≤ (work P).eval k := by
  rw [work,Polynomial.eval_add,mul_add]
  have hh := BinaryGate.budget k P
  omega

theorem circuit (c l : Col) (z : Ω) {F : Map} (P : Polynomial ℕ)
    (hf : Cost k F (P.eval k)) :
    Cost k (instruction k c l F z) ((work P).eval k) := by
  let G := fun X ↦ put k c X (moved k (row k l X) z (row k c X))
  have hg : Builds W (pull G W) ((d+1)*n*w*(adder w + adder w)) :=
    bundle (PublicRefresh.supply k c (into k c l z))
  have hh := PublicRefresh.compose k hg hf
  exact ⟨fun i ↦ (hh.1 i).budget (budget k P),hh.2.budget (budget k P)⟩

noncomputable def total (P : Polynomial ℕ) := PublicRefresh.total (work P)

theorem gates (c : Col) (j : ℕ → Col) (T : Tape) {F : Map} (P : Polynomial ℕ)
    (hf : Cost k F (P.eval k)) :
    Cost k (output k c j F T) ((total P).eval k) :=
  PublicRefresh.circuit k c (F := program k c j F T) (work P)
    (fun i _ ↦ circuit k c (j i) (RefreshTrace.coins k T i) P hf)

end

/-! ## A sufficient average bit refresh condition for stored circular security -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "n" => Nat.choose (aux k) 2
local notation "t" => (width (FreeSet.index k)/3)
local notation "regular" => OuterLWE.Secure FreeSet.index aux
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))

/-- The error is measured on a single fresh independent random bit.
Only ordinary zero samples under the same key are available as helpers. -/
def Available (z u : ℕ) :=
  ∃ (c : Col) (j : ℕ → Col) (F : Map), Slots k c j F ∧ Cost k F u ∧
    16 * (n:ℝ) * ↑(t:ℕ) * risk k c F ≤ (limit z k : ℝ) + 1

theorem sufficient (hr : SmudgedRow.Ready k) (z : ℕ) (P : Polynomial ℕ)
    (hs : Available k z (P.eval k)) : BitScale.Single k z ((total P).eval k) := by
  obtain ⟨c,j,F,hj,hg,he⟩ := hs
  obtain ⟨T,_,ht⟩ := Finset.exists_min_image Finset.univ
    (fun T ↦ BitScale.risk k {c} (output k c j F T)) Finset.univ_nonempty
  have hh := (Finset.le_expect Finset.univ_nonempty ht).trans (average k hr hj)
  refine ⟨c,output k c j F T,gates k c j T P hg,?_⟩
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
    (by norm_num)).trans ?_
  convert he using 1
  ring

end

section
local notation "regular" => OuterLWE.Secure FreeSet.index aux

theorem family (hl : regular) (z : ℕ) (P : Polynomial ℕ)
    (hs : ∀ᶠ i in atTop, Available i z (P.eval i)) : Operational.Reusable noise ∧ Full := by
  refine BitScale.single hl z (total P) ?_
  filter_upwards [SmudgedRow.ready,hs] with i hi hh using sufficient i hi z P hh

end

end FormalProof4FHE.LWE.GSWOneCircular.AverageRefresh

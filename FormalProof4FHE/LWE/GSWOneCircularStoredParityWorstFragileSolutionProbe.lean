import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileSolutionTransfer

/-! # Transport adaptive tests through the two public-row transformations -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)


local notation "read" => unpack g PP


variable (a : Option (Fin (dimension k))) (i : Carry.IndexAt k)
local notation "G" => transport k a i

def shifted (s t : Secret k) (v : View k) :=
  save (revise k e t s (read v))

theorem residual_public (s t : Secret k) : residual k e t s j₀ = 0 := by
  simp only [residual,Layout.cross,Swap.first,Fin.addCases_left]

theorem shifted_edit (s t : Secret k) (v : View k) :
    shifted k e s t (Carry.edit k (Carry.roll k i) v) =
      Carry.edit k (Carry.roll k i) (shifted k e s t v) := by
  simp only [shifted,Carry.edit,revise,unpack,readView_storeTranscript,Pi.sub_apply,
    residual_public,sub_zero]
  apply congrArg (storeTranscript (native k))
  refine Prod.ext rfl ?_
  funext l
  by_cases h : l = j₀ <;> simp [h,residual_public]

theorem shifted_erase (s t : Secret k) (v : View k) :
    shifted k e s t (eraseMap k a v) = eraseMap k a (shifted k e s t v) := by
  cases a with
  | none => rfl
  | some j =>
    simp only [eraseMap,shifted,Homogeneous.clear,revise,unpack,readView_storeTranscript,
      Pi.sub_apply,residual_public,sub_zero]
    apply congrArg (storeTranscript (native k))
    refine Prod.ext rfl ?_
    funext l
    by_cases h : l = j₀ <;> simp [h,residual_public]

theorem shifted_transport (s t : Secret k) (X : Batch k) :
    shifted k e s t (G (save X)) = G (save (revise k e t s X)) := by
  simp only [transport,Function.comp_apply,shifted_erase,shifted_edit]
  simp only [shifted,unpack,readView_storeTranscript]

noncomputable def transportBudget (B : Polynomial ℕ) := queryPoly (queryPoly (Homogeneous.Gates.budget B))

theorem transport_bit {B : Polynomial ℕ} (o : View k → Bool)
    (ho : Builds (Circuit.wires k) {o} (B.eval k)) :
    Builds (Circuit.wires k) {o ∘ G} ((transportBudget B).eval k) := by
  let j : Fin N := ⟨0,(depth_pos k).trans (depth_le k)⟩
  have hh := Homogeneous.Gates.erase_size k (fun v _ ↦ o v) a j ho
  rw [erased] at hh
  exact Equation.Gates.undo k hh i

def transportProbe (p : Probe k) : Probe k := { p with
  selector := ⟨p.selector.pick ∘ G, p.selector.answer ∘ G⟩ }

theorem transport_cost {B : Polynomial ℕ} (p : Probe k)
    (h : selectionCost k p.selector (B.eval k)) :
    selectionCost k (transportProbe k a i p).selector ((transportBudget B).eval k) :=
  ⟨fun l j ↦ transport_bit k a i _ (h.1 l j),fun l ↦ transport_bit k a i _ (h.2 l)⟩

theorem transport_detects {m : ℕ} (p : Fin (m+1) → Probe k) (s : Secret k) (X : Batch k) :
    detects k p s (read (G (save X))) ↔ detects k (transportProbe k a i ∘ p) s X := by
  unfold detects
  apply exists_congr
  intro l
  have ht := shifted_transport k (p l).layout a i s (p l).center X
  unfold shifted at ht
  simp only [atypical,observed,selectedDistance,ht,transportProbe,Function.comp_apply]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile

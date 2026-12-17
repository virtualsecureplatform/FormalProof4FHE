import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFixedMatrix

/-! # Exterior advice with all masks and every body outside a line's internal pairs -/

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


local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

local notation "read" => unpack g PP

def suppress (i : Idx) (v : View k) : View k :=
  let x := read v
  save (x.1,fun j ↦ if Avoid.touches (grid k i) g PP j then 0 else x.2 j)

theorem suppress_eq (i : Idx) (v : View k) (s a : Secret k) :
    suppress k i (corrected k v s a i) = suppress k i v := by
  simp only [suppress,corrected,unpack,readView_storeTranscript,revise]
  apply congrArg (storeTranscript g)
  refine Prod.ext rfl ?_
  funext j
  by_cases h : Avoid.touches (grid k i) g PP j = true
  · simp [h]
  have hz : residual k (grid k i) a s j = 0 := by
    by_contra hn
    exact h (support_pair k i a s j hn).1
  simp [hz]

theorem suppress_wires (i : Idx) :
    Builds (Circuit.wires k) (pull (suppress k i) (Circuit.wires k)) 0 := by
  have he : pull (suppress k i) (Circuit.wires k) = Set.range
      (fun j : Index N M (width k) ↦ fun v ↦ bit j (read (suppress k i v))) := by
    unfold Circuit.wires stored pull batch unpack
    rw [Set.image_image,← Set.range_comp]
    rfl
  rw [he]
  have hb (j : Index N M (width k)) :
      Builds (Circuit.wires k) {fun v ↦ bit j (read (suppress k i v))} 0 := by
    rcases j with ⟨_|l,c,d⟩
    · simp only [suppress,unpack,readView_storeTranscript,bit]
      by_cases h : Avoid.touches (grid k i) g PP c = true
      · simp only [h,ite_true]
        exact .constant _ _
      simp only [ite_eq_right h]
      exact single ⟨_,⟨(none,c,d),rfl⟩,rfl⟩
    · simp only [suppress,unpack,readView_storeTranscript,bit]
      exact single ⟨_,⟨(some l,c,d),rfl⟩,rfl⟩
  simpa only [mul_zero] using! bank _ hb

theorem suppress_reads (i : Idx) (u : Reader k) {n : ℕ} (hu : Reads k u n) :
    Reads k (u ∘ suppress k i) n := by
  intro l
  have ha := (hu l).subst (suppress k i)
  rw [show pull (suppress k i) {fun v ↦ u v l} =
    {(fun v ↦ u v l) ∘ suppress k i} from Set.image_singleton] at ha
  simpa only [zero_add] using! Builds.series (suppress_wires k i) ha

def sideStrategy (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → Reader k) :
    Strategy k :=
  ⟨i,fun _ ↦ Swap.fallback k,t,fun b ↦ u b ∘ suppress k i⟩

def sideHit (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → Reader k)
    (v : View k) : Prop :=
  ∃ y, SignedSIS.Solves k v y ∧
    let b := externalBits k (grid k i) (leg k y)
    t b (hiddenBits k (grid k i) (leg k y)) = u b (suppress k i v)

theorem side_exposed (i : Idx) (t : OutsideBits k → Tag k) (u : OutsideBits k → Reader k)
    (v : View k) (h : sideHit k i t u v) : exposed k (sideStrategy k i t u) v := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨y,hy,?_⟩
  let s := leg k y
  let b := externalBits k (grid k i) s
  change t b (hiddenBits k (grid k i) s) =
    u b (suppress k i (corrected k v s (Swap.fallback k) i))
  rw [suppress_eq]
  exact he

theorem side_secure (hl : Hard depth) (B : Polynomial ℕ)
    (I : ∀ j, Fin (prime j ^ 2)) (T : ∀ j, OutsideBits j → Tag j)
    (U : ∀ j, OutsideBits j → Reader j)
    (ht : ∀ j b, BalancedTag (T j b))
    (hu : ∀ j b, Reads j (U j b) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (sideHit j (I j) (T j) (U j)))) := by
  refine negligible_of_le ?_ (exposed_secure hl B (fun j ↦ sideStrategy j (I j) (T j) (U j))
    (fun j b ↦ ⟨ht j b,suppress_reads j _ _ (hu j b)⟩))
  exact fun j ↦ ENNReal.ofReal_le_ofReal (planted_mono j (side_exposed j _ _ _))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile

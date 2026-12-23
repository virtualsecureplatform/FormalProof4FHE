import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountExposed

/-! # Resolving almost a full word on each grid line -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Fragile (grid prime removed pairs mass altered)
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "key" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable (i : Fin (Fragile.prime k ^ 2)) (s : Secret k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval)

open Correction.Affine.Digits
open Fragile (transport eraseMap leg signedPrefix possible plantedMass)
local notation "read" => unpack (native k) (publicSamples k)
local notation "j₀" => Swap.first k

variable {L : Type} (p : View k → L) (m : ℕ)

local notation "R" => ZMod (modulus k)
local notation "cap" => (narrowPrecision k + GSWOneCircular.weight k)
variable (t : L)

abbrev RangeAt (j : ℕ) := Fin (narrowPrecision j + GSWOneCircular.weight j + 2)
variable {A : Type} [AddCommGroup A] (g : Batch k →+ A) (j : Fin (count k))

theorem zero_of_reads (hr : readsSketch k f s p t g) : holdsPrefix k f s p t 0 :=
  ⟨0,quiet_zero k,by simp,hr _ (quiet_zero k) (map_zero _)⟩

def realizes (U : RangeAt k → Batch k) : Prop :=
  ∀ x, quiet k (U x) ∧ (U x).2 - binaryEmbed s ᵥ* (U x).1 = Pi.single j (x.val : R)

theorem separated (hr : readsSketch k f s p t g) (hn : ¬smallPeriod k f s p t j)
    (U : RangeAt k → Batch k) (hu : realizes k s j U)
    (x y : RangeAt k) (h : x < y) : g (U x) ≠ g (U y) := by
  intro he
  apply hn
  refine ⟨y.val-x.val,Nat.sub_pos_of_lt h,?_,?_⟩
  · have hy : y.val < cap + 2 := y.isLt
    omega
  have hz := quiet_sub k _ _ (hu y).1 (hu x).1
  have hg : g (U y - U x) = 0 := by rw [map_sub,he,sub_self]
  refine ⟨U y - U x,hz,?_,hr _ hz hg⟩
  rw [sub_phase k s _ _ _ _ (hu y).2 (hu x).2,Nat.cast_sub (Nat.le_of_lt h)]
  funext l
  by_cases h' : l = j <;> simp [h']

theorem resolves (hr : readsSketch k f s p t g) (hn : ¬smallPeriod k f s p t j)
    (U : RangeAt k → Batch k) (hu : realizes k s j U) :
    Function.Injective (g ∘ U) := by
  intro x y he
  rcases lt_trichotomy x y with h|h|h
  · exact False.elim (separated k f s p t g j hr hn U hu x y h he)
  · exact h
  exact False.elim (separated k f s p t g j hr hn U hu y x h he.symm)

def bodySteps (x : RangeAt k) : Batch k := (0,Pi.single j (x.val : R))

theorem body_realizes (h : baseChange k i s j ≠ 0) :
    realizes k s j (bodySteps k j) := by
  let y : lineGroup k i := ⟨baseChange k i s,line_contains k i s⟩
  have hz := pure_quiet k i y
  have h₁ : j₀ ≠ j := fun he ↦ h (by rw [← he]; exact hz.2.1)
  have h₂ (l) : TopBit.row k l ≠ j := fun he ↦ h (by rw [← he]; exact (hz.2.2 l).2)
  intro x
  refine ⟨⟨fun _ ↦ rfl,?_,fun l ↦ ⟨fun _ ↦ rfl,?_⟩⟩,?_⟩
  · simp [bodySteps,h₁]
  · simp [bodySteps,h₂]
  simp [bodySteps]

theorem full_column (U : SignedSIS.Solver k) (v : View k) (hv : allLines k p U v)
    (hr : readsSketch k (signedPrefix k U) (leg k (U v)) p (p v) g) :
    ∃ l, baseChange k i (leg k (U v)) l ≠ 0 ∧
      Function.Injective (g ∘ bodySteps k l) ∧
      ∀ V, realizes k (leg k (U v)) l V → Function.Injective (g ∘ V) := by
  obtain ⟨l,hl,hn⟩ := hv.2 (zero_of_reads k _ _ _ _ _ hr) i
  have hh := resolves k _ _ _ _ g l hr hn
  exact ⟨l,hl,hh _ (body_realizes k i _ l hl),hh⟩


def maskSteps (a : Fin N) (x : RangeAt k) : Batch k :=
  (Matrix.of (fun r l ↦ if r = a then -((Pi.single j (x.val : R) : Body k) l) else 0),0)

theorem mask_realizes (h : baseChange k i s j ≠ 0) (a : Fin N) (ha : s a = true) :
    realizes k s j (maskSteps k j a) := by
  intro x
  have hz := (body_realizes k i s j h x).1
  have h₁ : (Pi.single j (x.val : R) : Body k) j₀ = 0 := hz.2.1
  have h₂ (l) : (Pi.single j (x.val : R) : Body k) (TopBit.row k l) = 0 := (hz.2.2 l).2
  refine ⟨⟨fun r ↦ ?_,rfl,fun l ↦ ⟨fun r ↦ ?_,rfl⟩⟩,?_⟩
  · simp [maskSteps,h₁]
  · simp [maskSteps,h₂]
  funext l
  simp [maskSteps,vecMul,dotProduct,binaryEmbed,mul_ite,ha]

theorem body_and_masks (U : SignedSIS.Solver k) (v : View k) (hv : allLines k p U v)
    (hr : readsSketch k (signedPrefix k U) (leg k (U v)) p (p v) g) :
    ∃ l, baseChange k i (leg k (U v)) l ≠ 0 ∧
      Function.Injective (g ∘ bodySteps k l) ∧
      ∀ a, leg k (U v) a = true → Function.Injective (g ∘ maskSteps k l a) := by
  obtain ⟨l,hl,hb,hm⟩ := full_column k i p g U v hv hr
  exact ⟨l,hl,hb,fun a ha ↦ hm _ (mask_realizes k i _ l hl a ha)⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountResolve

/-! # Excluding successful solvers with a collision on every active column -/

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

variable (A : Type) [AddCommGroup A]

def coarse (U : SignedSIS.Solver k) (v : View k) : Prop :=
  ∃ (l : LinesAt k) (g : Batch k →+ A),
    readsSketch k (signedPrefix k U) (leg k (U v)) p (p v) g ∧
    ∀ j, baseChange k l (leg k (U v)) j ≠ 0 →
      ¬ Function.Injective (g ∘ bodySteps k j) ∨
      ∃ a, leg k (U v) a = true ∧ ¬ Function.Injective (g ∘ maskSteps k j a)

theorem coarse_excluded (U : SignedSIS.Solver k) (v : View k)
    (h : coarse k p A U v) : ¬allLines k p U v := by
  intro hv
  obtain ⟨l,g,hr,hg⟩ := h
  obtain ⟨j,hj,hb,hm⟩ := body_and_masks k l p g U v hv hr
  rcases hg j hj with hn | ⟨a,ha,hn⟩
  · exact hn hb
  exact hn (hm a ha)

theorem coarse_secure (hl : Hard depth) (B : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j))
    {T : ℕ → Type} [∀ j, Fintype (T j)] (P : ∀ j, View j → T j)
    (S : ℕ → Type) [∀ j, AddCommGroup (S j)] :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (fun v ↦
      SignedSIS.Solves j v (F j v) ∧ coarse j (P j) (S j) (F j) v))) := by
  refine negligible_of_le ?_ (unexposed_secure hl B F hf P)
  intro j
  apply ENNReal.ofReal_le_ofReal
  apply Fragile.planted_mono
  exact fun v h ↦ ⟨h.1,coarse_excluded j (P j) (S j) (F j) v h.2⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

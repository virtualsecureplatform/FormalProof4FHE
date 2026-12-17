import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelectiveCountSketch

/-! # A necessary simultaneous condition on signed SIS success -/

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

variable (U : SignedSIS.Solver k)

def largeAt (v : View k) : Prop :=
  SignedSIS.Solves k v (U v) ∧ ∀ j,
    ¬shortLine k (signedPrefix k U) j (leg k (U v)) p m (p v)

theorem large_sketch {A : Type} [AddCommGroup A] (v : View k)
    (h : largeAt k p m U v) (R : Batch k →+ A)
    (hr : readsSketch k (signedPrefix k U) (leg k (U v)) p (p v) R) :
    ¬ smallSketch k i (leg k (U v)) m R :=
  fun he ↦ h.2 i (sketch_short k _ i _ p m (p v) R hr he)

theorem image_lower {A : Type} [AddCommGroup A] (v : View k)
    (h : largeAt k p m U v) (R : Batch k →+ A)
    (hr : readsSketch k (signedPrefix k U) (leg k (U v)) p (p v) R) :
    m < (Finset.univ.image (fun x : lineGroup k i ↦ R (0,x.val))).card :=
  lt_of_not_ge fun he ↦ large_sketch k i p m U v h R hr (pure_sketch k i _ m R he)

theorem solver_sketch_secure (hl : Hard depth) (B Q : Polynomial ℕ)
    (F : ∀ j, SignedSIS.Solver j) (hf : ∀ j, Fits j (signedPrefix j (F j)) (B.eval j))
    {T A : ℕ → Type} [∀ j, Fintype (T j)] [∀ j, AddCommGroup (A j)]
    (P : ∀ j, View j → T j)
    (h : ∀ j v, SignedSIS.Solves j v (F j v) →
      ∃ (l : Fin (Fragile.prime j ^ 2)) (R : Batch j →+ A j),
        readsSketch j (signedPrefix j (F j)) (leg j (F j v)) (P j) (P j v) R ∧
        smallSketch j l (leg j (F j v)) (Q.eval j) R) :
    negligible (fun j ↦ ENNReal.ofReal (SignedSIS.success j (F j))) := by
  refine negligible_of_le ?_ (solver_short_secure hl B Q F hf P)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine Fragile.planted_mono j (A := fun v ↦ SignedSIS.Solves j v (F j v)) ?_
  intro v hv
  obtain ⟨l,R,hr,he⟩ := h j v hv
  exact ⟨hv,l,sketch_short j _ l _ _ _ _ R hr he⟩

theorem failure_large (hl : Hard depth) (hc : ¬Circular) :
    ∃ (B : Polynomial ℕ) (F : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (B.eval j) (F j)) ∧
      ∀ (Q : Polynomial ℕ) (T : ℕ → Type) [∀ j, Fintype (T j)] (P : ∀ j, View j → T j),
        ¬negligible (fun j ↦ ENNReal.ofReal (plantedMass j
          (largeAt j (P j) (Q.eval j) (F j)))) := by
  obtain ⟨B,F,hf,hn⟩ := (SignedSIS.failure_iff
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)).mp hc
  refine ⟨B,F,hf,?_⟩
  intro Q T _ P he
  have hp (j) : Fits j (signedPrefix j (F j)) (B.eval j) :=
    fun x ↦ ((hf j).2 (.inl (.inl x))).1
  apply hn
  refine negligible_of_le ?_ (negligible_ofReal_add (solver_short_secure hl B Q F hp P) he)
  intro j
  apply ENNReal.ofReal_le_ofReal
  refine Fragile.planted_union j (fun v ↦ SignedSIS.Solves j v (F j v)) _ _ ?_
  intro v hv
  by_cases h : ∃ l, shortLine j (signedPrefix j (F j)) l (leg j (F j v)) (P j) (Q.eval j) (P j v)
  · exact Or.inl ⟨hv,h⟩
  exact Or.inr ⟨hv,not_exists.mp h⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Disclosure.Selective.Counts

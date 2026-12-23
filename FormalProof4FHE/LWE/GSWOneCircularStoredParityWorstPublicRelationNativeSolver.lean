import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationNativeUniform
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPivot

/-! # Removing the secret and the visible view from a native SIS solver -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection
open LeftoverHash LatticeCrypto
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public.Rows (Mask narrowBox)
open TFHE.NoiseBounds
open scoped Classical
open Disclosure.Selective.Counts
open Correction.Affine.Rigidity.Public (swap)
variable (k : ℕ)

local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "pub" => publicSamples k
local notation "E" => wideRadius k
local notation "row" => publicColumn (native k) (n := N) (p := pub)
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "V" => Fin N → R

local notation "key" => fixedRealView (p := pub) (native k) (fresh k)
local notation "J" => Option (Fin N) × Fin M
variable (s : Secret k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (Has)
open IntervalCover.Circuit.Gates.Elimination (state)

abbrev Solver := Challenge k → System.Vec k
abbrev Assisted := Secret k → Observation k → Solver k

def inputBits : Signals (Challenge k) :=
  state (width k) (fun t : System.Coord k × Fin N ↦ fun C : Challenge k ↦ C t.1 t.2)

def fits (g : Solver k) (b : ℕ) :=
  ∀ i, Has (inputBits k) (width k) (fun C ↦ g C i) b

noncomputable def score (g : Solver k) :=
  expectation ($ᵗ Challenge k) fun C ↦ if solves k C (g C) then (1:ℝ) else 0

def HardSIS :=
  ∀ (B : Polynomial ℕ) (G : ∀ n, Solver n), (∀ n, fits n (G n) (B.eval n)) →
    negligible (fun n ↦ ENNReal.ofReal (score n (G n)))

variable (F : Assisted k)

def event (C : Challenge k) (o : Observation k) := solves k C (F s o C)

noncomputable def assistedRate :=
  expectation ($ᵗ Secret k) fun u ↦ joint k u (event k u F)

theorem fixing :
    ∃ a : Secret k × Observation k,
      assistedRate k F ≤ score k (F a.1 a.2) + separation k := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ
    (fun b : Secret k × Observation k ↦ score k (F b.1 b.2)) Finset.univ_nonempty
  refine ⟨a,?_⟩
  unfold assistedRate
  rw [← expectation_const ($ᵗ Secret k) (score k (F a.1 a.2) + separation k)]
  apply Span.mono_E
  intro u
  refine (sub_le_iff_le_add'.mp (abs_le.mp (native_uniform k u (event k u F))).2).trans ?_
  unfold productRate
  rw [swap ($ᵗ Challenge k)]
  refine add_le_add_left ?_ _
  conv_rhs => rw [← expectation_const (key u) (score k (F a.1 a.2))]
  exact Span.mono_E _ fun X ↦ ha (u,redact k X) (Finset.mem_univ _)

theorem assisted_secure (hs : HardSIS) (B : Polynomial ℕ) (G : ∀ n, Assisted n)
    (hg : ∀ n u o, fits n (G n u o) (B.eval n)) :
    negligible (fun n ↦ ENNReal.ofReal (assistedRate n (G n))) := by
  choose a h using fun n ↦ fixing n (G n)
  exact negligible_of_le (fun n ↦ ENNReal.ofReal_le_ofReal (h n))
    (negligible_ofReal_add (hs B (fun n ↦ G n (a n).1 (a n).2) (fun n ↦ hg n _ _))
      separation_small)

theorem assisted_iff : HardSIS ↔
    ∀ (B : Polynomial ℕ) (G : ∀ n, Assisted n),
      (∀ n u o, fits n (G n u o) (B.eval n)) →
      negligible (fun n ↦ ENNReal.ofReal (assistedRate n (G n))) := by
  refine ⟨assisted_secure,?_⟩
  intro h B G hg
  let A := fun n (_ : Secret n) (_ : Observation n) ↦ G n
  refine negligible_of_le ?_ (negligible_ofReal_add
    (h B A (fun n _ _ ↦ hg n)) separation_small)
  intro n
  apply ENNReal.ofReal_le_ofReal
  unfold assistedRate
  rw [← expectation_const ($ᵗ Secret n) (separation n),← expectation_add]
  conv_lhs => rw [← expectation_const ($ᵗ Secret n) (score n (G n))]
  apply Span.mono_E
  intro u
  have ht := (abs_sub_le_iff.mp (native_uniform n u (event n u (A n)))).2
  have he : productRate n u (event n u (A n)) = score n (G n) := by
    simp only [productRate,score,event,A]
    apply congrArg (expectation _)
    funext C
    exact expectation_const (fixedRealView (p := publicSamples n) (native n) (fresh n) u)
      (if solves n C (G n C) then (1:ℝ) else 0)
  rw [he] at ht
  linarith


end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.NativeSIS

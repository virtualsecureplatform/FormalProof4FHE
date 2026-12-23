import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCompile

/-! # Recovery on every approximate GSW hint with a common polynomial circuit -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Correction.Affine.Rigidity.Public.Rows (accepts index)

abbrev Input (m : ℕ) := (Fin m → Batch k) × Batch k × Batch k
abbrev Solver (m : ℕ) := Input k m → Secret k

variable {m : ℕ}

def wires : Signals (Input k m) :=
  (⋃ i : Fin m, pull (fun x : Input k m ↦ x.1 i) raw) ∪
    pull (fun x : Input k m ↦ x.2.1) raw ∪ pull (fun x : Input k m ↦ x.2.2) raw

def recovers (g : Solver k m) (B : ℕ) (U : Fin m → Pad k) (D : Pad k) :=
  ∀ (s : Secret k) (y : Body k) (b : Fin m → Body k) (H : Batch k),
    Small k (wideRadius k) (y - binaryEmbed s ᵥ* D) →
    (∀ i, Small k (narrowPrecision k) (b i - binaryEmbed s ᵥ* U i)) →
    Small k B (H.2 - (binaryEmbed s ᵥ* H.1 + signal s)) →
    g (fun i ↦ (U i,b i), (D,y), H) = s

noncomputable def solverRisk (g : Solver k m) (B : ℕ) :=
  𝔼 U : Fin m → Pad k, 𝔼 D : Pad k, if recovers k g B U D then (0:ℝ) else 1

noncomputable def compiled {l : ℕ} (v : Fin l → Body k) : Solver k m :=
  fun x ↦ selectKey k f (fun i ↦ (x.1 i).1) v x.2.1 (fun i ↦ (x.1 i).2) x.2.2

theorem compiled_bound {l : ℕ} (Q : Polynomial ℕ) (v : Fin l → Body k) :
    solverRisk k (compiled k f (m := m) v) ((Q.eval k + 1) * GSWOneCircular.weight k) ≤
      risk k f (tolerance Q k) m v := by
  apply Finset.expect_le_expect
  intro U _
  apply Finset.expect_le_expect
  intro D _
  have h : solves k f U v (tolerance Q k) D →
      recovers k (compiled k f v) ((Q.eval k+1)*GSWOneCircular.weight k) U D := by
    intro hs s y b H hy hb hh
    apply hs s y b H
    · exact fun j ↦ hy (index k j)
    intro i j
    refine (TFHE.NoiseBounds.centeredRepr_add_natAbs_le _ _).trans
      ((Nat.add_le_add (hb i j) (hh j)).trans ?_)
    unfold tolerance
    rw [mul_add]
    exact Nat.add_le_add (Nat.le_mul_of_pos_left _ (by omega)) le_rfl
  by_cases hs : solves k f U v (tolerance Q k) D
  · rw [ite_eq_left hs,ite_eq_left (h hs)]
  rw [ite_eq_right hs]
  split <;> norm_num

theorem direct {X : Type} {Z : Signals X} (U : X → Batch k) (hu : pull U raw ⊆ Z) :
    BatchSize Z W U 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨a,rfl⟩
    exact hu ⟨_,⟨(some i,j,a),rfl⟩,rfl⟩
  intro j
  apply Builds.wires
  rintro _ ⟨a,rfl⟩
  exact hu ⟨_,⟨(none,j,a),rfl⟩,rfl⟩

theorem compiled_size (L P : Polynomial ℕ) (hf : Fits k f (L.eval k))
    (v : Fin ((noiseSize P).eval k) → Body k) (o : Fin N) :
    Builds (wires k (m := (poolSize P).eval k)) {fun x ↦ compiled k f v x o}
      ((selectCost L P).eval k) := by
  refine selector_build k (X := Input k ((poolSize P).eval k)) f L P hf Prod.fst (fun x ↦ x.2.1) (fun x ↦ x.2.2) ?_ ?_ ?_ v o
  · intro i
    apply direct
    exact fun _ h ↦ Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨i,h⟩))
  · exact direct k _ (fun _ h ↦ Or.inl (Or.inr h))
  exact direct k _ (fun _ h ↦ Or.inr h)

theorem solver_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (T₀ J : Polynomial ℕ), ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ g : Solver i (T₀.eval i),
        (∀ o, Builds (wires i) {fun x ↦ g x o} (J.eval i)) ∧
        solverRisk i g ((Q.eval i+1)*GSWOneCircular.weight i) ≤
          (1/2:ℝ)^i + (1/2:ℝ)^i := by
  obtain ⟨L,P,F,hf,hh⟩ := simultaneous_of_failure hl hn
  refine ⟨poolSize P,selectCost L P,fun Q ↦ (hh Q).mono ?_⟩
  rintro i ⟨v,hv⟩
  exact ⟨compiled i (F i) v,compiled_size i (F i) L P (hf i) v,
    (compiled_bound i (F i) Q v).trans hv⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

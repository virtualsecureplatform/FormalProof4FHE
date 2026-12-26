import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSelect

/-! # Failure of fresh security implies simultaneous recovery on structured hints -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem finite (hk : 3 ≤ k) (p B : ℕ) (hp : 0 < p)
    (hs : ∀ s, 3 ≤ (p:ℝ) * score k f s) (ht : (p:ℝ) * tax k B ≤ 1) :
    ∃ v : Fin (p*(ticketBits k+1)) → Body k,
      risk k f B (p*(maskBits k+k)) v ≤ (1/2:ℝ)^k + (1/2:ℝ)^k := by
  obtain ⟨v,hv⟩ := noise_list k f p hp
  exact ⟨v,(risk_bound k f v hk p B hv _).trans
    (add_le_add (simultaneous k f p B hs ht) le_rfl)⟩

def tolerance (Q : Polynomial ℕ) (i : ℕ) :=
  (Q.eval i + 1) * (narrowPrecision i + GSWOneCircular.weight i)

def Simultaneous : Prop :=
  ∃ (L P : Polynomial ℕ) (F : ∀ i, Guess i), (∀ i, Fits i (F i) (L.eval i)) ∧
    ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ v : Fin ((noiseSize P).eval i) → Body i,
        risk i (F i) (tolerance Q i) ((poolSize P).eval i) v ≤
          (1/2:ℝ)^i + (1/2:ℝ)^i

attribute [local irreducible] score in
theorem simultaneous_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    Simultaneous := by
  obtain ⟨L,F,d,hf,hu⟩ := (circular_failure_iff hl).mp hn
  let P : Polynomial ℕ := 3 * (Polynomial.X+1)^d
  refine ⟨L,P,F,hf,fun Q ↦ ?_⟩
  have ht : ∀ᶠ i : ℕ in atTop, ((P.eval i : ℕ):ℝ) * tax i (tolerance Q i) < 1 :=
    eventually_small (scaled P (Mask.Transport.Flood.loss_negligible (tolerance Q) Q
      (fun _ ↦ le_rfl)))
  apply (hu.and_eventually ((eventually_ge_atTop 3).and ht)).mono
  rintro i ⟨hs,hi,he⟩
  rw [noise_eval,pool_eval]
  apply finite i (F i) hi _ _ _ _ he.le
  · simp [P]
  intro s
  simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  linarith only [hs s]

theorem circular_of_no_simultaneous (hl : Hard dimension) (h : ¬Simultaneous) : Circular :=
  Classical.byContradiction fun hn ↦ h (simultaneous_of_failure hl hn)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

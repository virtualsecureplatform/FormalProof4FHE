import FormalProof4FHE.LWE.GSWOneCircularExactColumnsCorrection

/-! # Security with a fixed number of exact inner products -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExactColumns
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open ScaledProduct (Feasible Short)

section

variable (u : AnchoredHint.Range)
local notation "m" => useRange u
local notation "keys" i:arg => Bits (DimFamily.len (useRange u) i)
local notation "tr" i:arg => NativeTriangle.Table (useRange u) i

local notation "coin" i:arg => Associated.Coins (useRange u) i

local notation "forms" i:arg => Fin (Nat.choose (DimFamily.len (useRange u) i) 2) →
  (Fin (Nat.choose (DimFamily.len (useRange u) i) 2) ×
    Fin (Nat.choose (DimFamily.len (useRange u) i) 2)) → ZMod (modulus (atRoot i))
local notation "gap" i:arg D:arg s:arg v:arg => PhaseLink.discrepancy (useRange u) i D s v
local notation "slots" i:arg => Fin (Nat.choose (DimFamily.len (useRange u) i) 2)
local notation "idx" i:arg => atRoot i

theorem menu (hl : Hard u.dim) (c : ℕ) (P T L J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (I : Type) [Fintype I] [Nonempty I], Fintype.card I ≤ J.eval i →
        ∀ (z : (keys i) → (coin i) → I) (a : (keys i) → (coin i) → Fin c → Option (slots i))
          (D : I → ViewObserver i) (U : I → (tr i) → (tr i)) (R : I → (tr i) → (forms i)),
          (∀ l, Mixture (StoredParity.Circuit.wires i) (D l) (P.eval i)) →
          (∀ l, Feasible m i (T.eval i) (L.eval i) (U l) (R l)) →
          (𝔼 s, 𝔼 r, gap i (D (z s r)) s
            (evaluate m i (U (z s r)) (R (z s r)) (a s r) s r)) ≤ ε i := by
  obtain ⟨ε,he,h⟩ := ScaledProduct.menu u hl P (bill+T) L (J*options c)
  refine ⟨ε,he,?_⟩
  filter_upwards [h,smaller] with i hi hk
  intro I hI hn hj z a D U R hd hf
  let H := Fin c → Option (slots i) × Fin (2*narrowPrecision (idx i)+1)
  have hh : Fintype.card (I × H) ≤ (J * options c).eval i := by
    rw [Polynomial.eval_mul,Fintype.card_prod]
    exact Nat.mul_le_mul hj (number m i hk)
  have hx := hi (I × H) hh (fun s r ↦ (z s r,advice m i (a s r) r))
    (fun j ↦ D j.1) (fun j ↦ U j.1 ∘ correct j.2) (fun j ↦ R j.1 ∘ correct j.2)
    (fun j ↦ hd _) (fun j ↦ by
      rw [Polynomial.eval_add]
      exact feasible m i hk j.2 (hf _))
  simpa only [ScaledProduct.exactPhase,Function.comp_apply,advice_runs,evaluate] using hx

end

end FormalProof4FHE.LWE.GSWOneCircular.ExactColumns

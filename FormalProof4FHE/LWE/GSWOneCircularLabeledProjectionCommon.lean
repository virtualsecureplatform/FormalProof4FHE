import FormalProof4FHE.LWE.GSWOneCircularSeedMeasurementsSecurity

/-! # One fixed projection for all randomized interval tests and translations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LabeledProjection
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate GSWQuadraticPreimage
open NativeSpread (SmallCost)
open FreeSet (aux)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open NativeLift (work)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open IntervalCover (noise radiusAt)

open OuterLWE (value predicted Factors draw)

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "W" => width k
local notation "V" j:arg => modulus j
local notation "Q" => modulus k
local notation "U" j:arg => OuterLWE.padding k j
local notation "O" => StoredParity.Circuit.View k
local notation "S" => StoredParity.Circuit.wires k
local notation "R" => radiusAt k
local notation "t" => retries k

local notation "J" => FreeSet.index k
local notation "D" => aux k
local notation "w" => width (FreeSet.index k)
local notation "Bit" f:arg => fun x ↦ (pure (f x) : ProbComp Bool)


local notation "χ" => noise k
local notation "η" => narrow (FreeSet.index k)
local notation "A" P:arg => Polynomial.eval k (queryPoly P)
local notation "Budget" P:arg => Polynomial.eval k (HelperEntropy.work (queryPoly P))

local notation "offer" => ViewObserver k
local notation "Obs" => HelperEntropy.Observation k
local notation "Ks" => Bits (dimension k)
local notation "save" => storeTranscript (native k) (n := dimension k) (p := publicSamples k)
local notation "V₀" => draw k (noise k) (FreeSet.index k) (aux k)

def Simulates (F : offer) (ε : ℝ) :=
  ∀ s z, |value k χ F s z - predicted k V₀ F s z| ≤ ε

theorem common (P : Polynomial ℕ) {δ : ℝ} (hd : SmallCost (V J) D M w (Budget P) η δ)
    (f : O → Bool) (hf : Builds S {f} (P.eval k)) :
    Simulates k (Bit f) (OuterLWE.residual k δ) := by
  intro s z
  rw [OuterLWE.fixed,OuterLWE.read]
  have hw : W-w+w = W := Nat.sub_add_cancel
    (Nat.pow_le_pow_left (Nat.succ_le_succ (FreeSet.below_outer k)) 2)
  have hg : Builds (batch Q N M (W-w+w)) {NativeHints.read k f z} (A P) := by
    rw [hw]
    exact NativeHints.read_gates k P f hf z
  have hs : SmallCost (V J) D M w (work N D M w (W-w+w) (A P)) η δ := by
    rw [hw]
    exact fun _ h ↦ hd _ (h.budget (OuterLWE.cost_bound k (queryPoly P)
      (FreeSet.below_outer k) (OuterLWE.fits k)))
  exact BinaryAux.compare (show U J = 2^(W-w) from rfl) (show V J = 2^w by unfold modulus; rfl)
    (OuterLWE.split k (FreeSet.below_outer k)) hg D R t (narrowPrecision J) η (narrow_support_bound J) hs s

def raw (s : Ks) (z : Obs) : ProbComp O :=
  (fun X ↦ save (X+z)) <$> Tangent.Twin.fixed χ M s

def prediction (s : Ks) (z : Obs) : ProbComp O := (fun X ↦ save (X s + z)) <$> V₀

theorem actual_eq (s : Ks) (z : Obs) (F : offer) :
    score (raw k s z) F = value k χ F s z := by
  simp only [score,raw,value,NativePublic.run,liftObserver,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,LawfulMonad.pure_bind]

theorem predicted_eq (s : Ks) (z : Obs) (F : offer) :
    score (prediction k s z) F = predicted k V₀ F s z := by
  simp only [score,prediction,OuterLWE.predicted,PartialSearch.event,expectation_map,PairBalance.test]

theorem promote (P : Polynomial ℕ) {ε : ℝ}
    (hc : ∀ f : O → Bool, Builds S {f} (P.eval k) → Simulates k (Bit f) ε)
    (F : offer) (hf : Mixture S F (P.eval k)) : Simulates k F ε := by
  let _ : Fintype O := Fintype.ofEquiv _ (encoding (native k) N (publicSamples k)).symm
  intro s z
  obtain ⟨f,ht,he⟩ := Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.fix _ hf
    (raw k s z) (prediction k s z)
  rw [← actual_eq,← predicted_eq]
  refine he.trans ?_
  change |score (raw k s z) (Bit f) - score (prediction k s z) (Bit f)| ≤ ε
  rw [actual_eq,predicted_eq]
  exact hc _ ht s z
end

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (P : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i, ∀ F : ViewObserver i, Mixture (StoredParity.Circuit.wires i) F (P.eval i) →
        Simulates i F (ε i) := by
  obtain ⟨δ,_,hδ,h⟩ := OuterLWE.uniform_cost _ _ hl (HelperEntropy.work (queryPoly P))
  exact ⟨_,OuterLWE.residual_small hδ,fun i ↦ promote i P (common i P (h i))⟩

end FormalProof4FHE.LWE.GSWOneCircular.LabeledProjection

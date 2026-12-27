import FormalProof4FHE.LWE.GSWOneCircularReadRateParameters

/-! # Security for adaptive reads of the original fresh GSW responses -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ReadRate

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open Extrapolate (score)
open Tangent.Clique.Direct.Flip.Original (size size_eq)

open NativeHints (observeBody translated)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open TFHE.NoiseBounds

open StoredParity.Circuit (Circular)
open NativeHints (genuine_body advantage_eq as_message)
open GSWQuadraticPreimage (splitEquiv)
open GSWMixedStoredView
open JointCompression (joint privateAt)
open NativeHints (record adjust body upperPart relevant address Label)
open BoundedMoment
open JointCompression (Close)
open PairBalance (test)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open NativeHints (penalty)

open NativeDiagonal (probe)
open DigitSlice (layer avg)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)
open LocalReserve (average total triangle convex selection)

open FreshSphere (flip flip_eq sphere)
open CountTails (balance loss hits radix exponent bits)
open InsideKey (restrict assemble)
open ProjectionTest (Near Private Energy label pooled)

open SparseClique (few supports center encode identity changeGap shift translate)
open HiddenPositions (Choices Enough risk reachNear reachFar)
open PrecisionGates (twoWidths twoWidths_fits)
open FreshSphere (order)

open BlockChoice (countAt cells hint support secret Draw)
open MarkedCells (capacity covers picked hit Pairs)
open SparseFlip (indicator)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted
  (levelRow gadgetBlock signal_product)
open SparseClique (slope direction cross)

open PairRecord (active trim)
open NativeMarks (keep)

open NativeRecord (Records effect put)

open Tangent.Clique.Direct.Reorder.Block
open Sketch (accept)
open AdaptiveProjection (difference)

open ReadFilter (Thin rest Pass Sparse)
open NativeAdaptive (counter)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic (adder)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (index_negligible)

/-! ## Negligibility after the record cost and every projection step -/

section

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

theorem slower : ∀ᶠ k in atTop, atRoot (atRoot k) ≤ symbols k := by
  filter_upwards [eventually_ge_atTop (100000000^2)] with k hk
  have hu : 100000000 ≤ Nat.sqrt k := Nat.le_sqrt.mpr hk
  unfold symbols rounds atRoot
  have ht : 4096 * (Nat.sqrt (2*(Nat.sqrt k+1))+1) ≤ Nat.sqrt k := by
    by_cases hb : Nat.sqrt (2*(Nat.sqrt k+1)) ≤ 16384
    · omega
    nlinarith [Nat.sqrt_le (2*(Nat.sqrt k+1))]
  omega

theorem tail : negligible (fun i ↦ ENNReal.ofReal ((1/2:ℝ)^symbols i)) := by
  refine negligible_of_eventuallyLE ?_ (index_negligible
    (index_negligible DiscreteGaussianTail.half_pow_negligible))
  filter_upwards [slower] with k hk
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

theorem small : negligible (fun i ↦ ENNReal.ofReal (cost i)) := by
  refine negligible_of_le ?_ (scaled (2*(Polynomial.X+2)) tail)
  intro i
  simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,
    Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact ENNReal.ofReal_le_ofReal (cost_le i)

noncomputable def charge (k : ℕ) (ε : ℝ) :=
  (k:ℝ)*AdaptiveProjection.fee k (depth k) (rounds k) (extra k) ε + (1/2:ℝ)^k * 2

theorem negligible_charge {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (charge i (ε i))) := by
  have h := negligible_ofReal_add he small
  have ht := scaled rowPolynomial (scaled ((Polynomial.X+1)^2) (negligible_ofReal_add h h))
  have hb : negligible (fun i ↦ ENNReal.ofReal (FreshEntropy.loss i * (ε i + cost i))) := by
    refine negligible_of_le ?_ ht
    intro i
    rw [FreshEntropy.loss,rowPolynomial_eval,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one,mul_assoc,mul_assoc,two_mul]
    exact le_rfl
  have hu := negligible_ofReal_add (scaled Polynomial.X (negligible_ofReal_add hb hb))
    (negligible_ofReal_add DiscreteGaussianTail.half_pow_negligible
      DiscreteGaussianTail.half_pow_negligible)
  refine negligible_of_le ?_ hu
  intro i
  rw [charge,mul_two,Polynomial.eval_X]
  exact le_rfl

end

/-! ## The original real-to-zero comparison for adaptive pair responses -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "L" => order k
local notation "A" => twoWidths (atRoot k)

def limit := ((extra k + 1)*(k+1)^8)/1152

theorem extra_eq : extra k = Nat.sqrt k / (32768*(L+1)) := by
  unfold extra rounds
  rw [Nat.div_div_eq_div_mul,← mul_assoc,show 1024*32 = 32768 from rfl]

theorem sufficient {a : ℕ}
    (ha : a * (37748736*(L+1)) ≤ (k+1)^8 * Nat.sqrt k) : a ≤ limit k := by
  rw [limit,Nat.le_div_iff_mul_le (by decide)]
  have hp : 0 < 32768*(L+1) := by positivity
  have hh : Nat.sqrt k ≤ (extra k+1) * (32768*(L+1)) := by
    rw [extra_eq]
    exact (Nat.lt_mul_div_succ (Nat.sqrt k) hp).le.trans_eq (Nat.mul_comm _ _)
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = a * (37748736*(L+1)) := by ring
    _ ≤ _ := ha
    _ ≤ (k+1)^8 * ((extra k+1) * (32768*(L+1))) := Nat.mul_le_mul_left _ hh
    _ = _ := by ring

theorem sparse {G : Pairs N} (hg : G.card ≤ limit k) : Sparse (groups k) (extra k) G := by
  have hh : G.card*1152 ≤ (extra k+1)*(k+1)^8 :=
    (Nat.le_div_iff_mul_le (by decide : 0 < 1152)).mp hg
  rw [Sparse]
  calc
    _ ≤ 2*G.card*(groups k)^2 := Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _)
    _ = G.card*1152*(k+1)^2 := by unfold groups; ring
    _ ≤ (extra k+1)*(k+1)^8*(k+1)^2 := Nat.mul_le_mul_right _ hh
    _ = (extra k+1)*(k+1)^10 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (supply k)

def Reads (G : StoredParity.Circuit.View k → Pairs N) (D : ViewObserver k) :=
  ∀ x, Sketch.accept (D x) ≠ 0 → (G x).card ≤ limit k

theorem finite (hk : 4096 ≤ k) (P B : Polynomial ℕ) {ε : ℝ}
    (hc : Close k A ((ReadGates.budget P B).eval k) ε)
    {D : ViewObserver k} {G : StoredParity.Circuit.View k → Pairs N}
    (hd : Mixture (StoredParity.Circuit.wires k) D (P.eval k))
    (hf : ReadGates.Flags k G (B.eval k)) (hr : Records k G D) (ht : Reads k G D) :
    ReadFilter.gap k D ≤ charge k ε := by
  have hg : NeZero (groups k) := ⟨by unfold groups; omega⟩
  have hb : NeZero (alphabet k) := ⟨by unfold alphabet; positivity⟩
  have hw : NeZero (window k) := ⟨by unfold window; omega⟩
  have hs : Thin k (groups k) (extra k) G D := fun x hx ↦ sparse k (ht x hx)
  exact ReadGates.finite k (labels k hk) (by unfold window groups; omega)
    (by unfold window; omega) (spectrum k) (count k) (area k hk) hc hf hr hd hs k
    (ReadGates.bound k P B)

end

theorem uniform (h : Hard twoWidths) (P B : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (G : StoredParity.Circuit.View i → Pairs (dimension i))
        (D : ViewObserver i), Mixture (StoredParity.Circuit.wires i) D (P.eval i) →
        ReadGates.Flags i G (B.eval i) → Records i G D → Reads i G D →
        ReadFilter.gap i D ≤ ε i := by
  obtain ⟨ε,he,hε⟩ := BinaryAux.transfer twoWidths twoWidths_fits h (ReadGates.budget P B)
  refine ⟨_,negligible_charge he,?_⟩
  filter_upwards [hε,eventually_ge_atTop 4096] with i hi hk
  exact fun _ _ hd hf hr ht ↦ finite _ hk _ _ hi hd hf hr ht

theorem security (h : Hard twoWidths) (P B : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hd : Small D P) (hr : ∀ᶠ i in atTop,
      ∃ G, ReadGates.Flags i G (B.eval i) ∧ Records i G (D i) ∧ Reads i G (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,hε⟩ := uniform h P B
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [hε,hr] with i hi hi'
  obtain ⟨G,hg,hr,ht⟩ := hi'
  exact ENNReal.ofReal_le_ofReal ((ReadFilter.advantage_le i (D i)).trans
    (hi G (D i) (hd i) hg hr ht))

end FormalProof4FHE.LWE.GSWOneCircular.ReadRate

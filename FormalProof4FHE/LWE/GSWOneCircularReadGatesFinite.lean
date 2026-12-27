import FormalProof4FHE.LWE.GSWOneCircularReadFilterRestore

/-! # The polynomial cost of filtering adaptive GSW reads -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.ReadGates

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

/-! ## Gating a randomized decision by the number of internal pairs -/

section

variable {X : Type} {S : Signals X} {a b n : ℕ}

theorem keep {D : X → ProbComp Bool} (h : Mixture S D a) (w : X → Bool)
    (hw : Builds S {w} b) (q : Bool → Bool) :
    Mixture S (fun x ↦ if q (w x) then D x else pure false) (a+b+1) := by
  obtain ⟨I,hI,p,f,hp,hn,hf,he⟩ := h
  refine ⟨I,hI,p,fun i x ↦ if q (w x) then f i x else false,hp,hn,?_,?_⟩
  · exact fun i ↦ combine (hf i) hw (fun u v ↦ if q v then u else false)
  intro x
  by_cases ht : q (w x) = true
  · simpa only [ht,ite_true] using he x
  simp [ht,Sketch.accept]

theorem occupied (G : X → Pairs n) (U : Finset (Fin n)) (d : ℕ)
    (hf : ∀ u, Builds S {fun x ↦ decide (u ∈ G x)} b) :
    Builds S {fun x ↦ decide (d+1 ≤ (active U ∩ G x).card)} (counter (n.choose 2) b) := by
  refine NativeAdaptive.count_gate (fun x ↦ active U ∩ G x) ?_ (d+1)
  intro u
  by_cases hu : u ∈ active U
  · simpa [hu] using hf u
  simpa [hu] using (Builds.constant S false).budget (Nat.zero_le b)

end

section

variable (k : ℕ)
local notation "wire" => StoredParity.Circuit.wires k
local notation "View" => StoredParity.Circuit.View k

local notation "set" => Finset (Fin (dimension k))

local notation "SetView" => StoredParity.Circuit.View k → Pairs (dimension k)
local notation "red" => NativeRecord.limit k

def Flags (G : SetView) (b : ℕ) :=
  ∀ u, Builds wire {fun x ↦ decide (u ∈ G x)} b

def work (b : ℕ) := counter ((dimension k).choose 2) b + 1

variable {G : StoredParity.Circuit.View k → Pairs (dimension k)} {a b : ℕ}
    {D : ViewObserver k}

theorem limit (d : ℕ) (U : set) (hf : Flags k G b) (hd : Mixture wire D a) :
    Mixture wire (red d G U D) (a + work k b) := by
  have he := keep hd _ (occupied G U d hf) (!·)
  simp only [work,← add_assoc]
  convert he using 1
  funext x
  unfold NativeRecord.limit
  by_cases hx : (active U ∩ G x).card ≤ d
  · simp [hx,show ¬ d+1 ≤ (active U ∩ G x).card by omega]
  simp [hx,show d+1 ≤ (active U ∩ G x).card by omega]

theorem remainder (d : ℕ) (U : set) (hf : Flags k G b) (hd : Mixture wire D a) :
    Mixture wire (rest k d G U D) (a + work k b) := by
  have he := keep hd _ (occupied G U d hf) id
  simp only [work,← add_assoc]
  convert he using 1
  funext x
  unfold rest
  by_cases hx : (active U ∩ G x).card ≤ d
  · simp [hx,show ¬ d+1 ≤ (active U ∩ G x).card by omega]
  simp [hx,show d+1 ≤ (active U ∩ G x).card by omega]

end

/-! ## The cost of all successive filters before invoking binary LWE -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "View" => StoredParity.Circuit.View k

variable {G : StoredParity.Circuit.View k → Pairs (dimension k)} {a b : ℕ}
    {D : ViewObserver k}

theorem increase {S : Signals View} {O : offer} (hd : Mixture S O a) (hab : a ≤ b) :
    Mixture S O b := by
  obtain ⟨I,hI,p,f,hp,hn,hf,he⟩ := hd
  exact ⟨I,hI,p,f,hp,hn,fun i ↦ (hf i).budget hab,he⟩

variable {r v h c d m₀ j w₀ : ℕ} [NeZero h] [NeZero v] [NeZero r] {g : ℕ} {ε : ℝ}
    (hs : RecordEnergy.Fits k r v c ((dimension k+1)^w₀))
    (hr : h ≤ r) (hh : 2 ≤ h) (hm : 48*r^2 ≤ m₀^2*h) (hb : h+m₀*j ≤ c)
    (hn : r*v ≤ dimension k) (hc : Close k w₀ g ε)
    (hf : Flags k G b)

include hs hr hh hm hb hn hc hf

theorem pass (hg : Records k G D) (hd : Mixture wire D a)
    (u : ℕ) (hu : a + u * work k b ≤ g) :
    Pass k r d G (AdaptiveProjection.fee k m₀ j d ε) u D := by
  induction u generalizing D a with
  | zero => exact True.intro
  | succ i ih =>
    rw [Nat.succ_mul] at hu
    rw [Pass]
    refine ⟨AdaptiveProjection.uniform k hs hr hh hm hb hn hg ?_,?_⟩
    · intro U
      exact hc _ (increase k (limit k d U hf hd) (by omega))
    intro U
    exact ih (ReadFilter.recorded k d G hg U) (remainder k d U hf hd) (by omega)

theorem finite (hg : Records k G D) (hd : Mixture wire D a) (ht : Thin k r d G D)
    (u : ℕ) (hu : a + u * work k b ≤ g) :
    ReadFilter.gap k D ≤ (u:ℝ)*AdaptiveProjection.fee k m₀ j d ε + (1/2:ℝ)^u * 2 :=
  ReadFilter.restore k r d G (by omega) ((Nat.le_mul_of_pos_right _ (NeZero.pos v)).trans hn)
    u D ht (pass k hs hr hh hm hb hn hc hf hg hd u hu)

end

/-! ## A common polynomial for the real and the discarded decisions -/

section

noncomputable def counterPoly (B : Polynomial ℕ) : Polynomial ℕ :=
  let n := size^2
  n * (n*(B+1) + n*(4*n+2)) + n + 1

noncomputable def budget (P B : Polynomial ℕ) := P + Polynomial.X * counterPoly B

theorem price (k : ℕ) (B : Polynomial ℕ) :
    work k (B.eval k) ≤ (counterPoly B).eval k := by
  simp only [counterPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,size_eq]
  unfold work counter adder
  rw [add_zero]
  have hh : (dimension k).choose 2 ≤ dimension k ^ 2 := Nat.choose_le_pow _ _
  gcongr

theorem bound (k : ℕ) (P B : Polynomial ℕ) :
    P.eval k + k * work k (B.eval k) ≤ (budget P B).eval k := by
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left k (price k B)) _

end

end FormalProof4FHE.LWE.GSWOneCircular.ReadGates

import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSlopeGateCarry

/-! # Multiplying a selected word by a bounded public digit -/

open OracleComp Matrix Filter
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
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Gates

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


variable {m q b : ℕ}
local notation "L" => (m*q*(m*m))
local notation "Test" f:arg Y:arg => accepts k f Y


open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
local notation "Port" => Equation k →+ T
local notation "sWidth" => (w+w)

def addPrice {β : Type} [CommSemiring β] (z : β) := z*(4*z+2)

def weightedCost {β : Type} [CommSemiring β] (u d v a c : β) :=
  let z := u+u
  (2*d+1)*(z*(stateCost u d v a+transition d v a+(c+z*(2*addPrice z))+1)+addPrice z)

theorem mod_size : D*D = 2^ww := by rw [pow_add]; rfl

theorem mask_value {P : Batch l → Prop} [DecidablePred P] {G : Batch l → T} {a : ℕ} (hc : Can raw P b)
    (hg : Has raw ww G a) :
    Has raw ww (fun Y ↦ if P Y then G Y else 0) (ww*(b+a+1)) := by
  have hh := IntervalCover.Circuit.Gates.Validation.select hc hg
  simpa only [decide_eq_true_eq] using! hh

set_option maxHeartbeats 600000 in
theorem weighted (hm : 1 ≤ m) (X : starts m q) {f : Family} (hf : ∀ a, Cheap k (f a) b)
    (t : ℕ) (ht : t ≤ w) {G : Batch l → T} {c : ℕ} (hg : Has raw ww G c) :
    Has raw ww (fun Y ↦ times (gaps k X f Y) t • G Y) (weightedCost w m L b c) := by
  let H := fun i : Fin (2*m+1) ↦ fun Y ↦ if times (gaps k X f Y) t = i.val then
    (i.val:T)*G Y else 0
  have hh (i : Fin (2*m+1)) :
      Has raw ww (H i) (ww*(stateCost w m L b+transition m L b+(c+ww*(2*adder ww))+1)) :=
    mask_value k (times_gate k hm X hf t ht (fun z ↦ z = i.val))
      (Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.times (mod_size k) hg (i.val:T))
  have he (Y : Batch l) : (∑ i, H i Y) = times (gaps k X f Y) t • G Y := by
    have hu := (bounded k (gaps k X f Y) m hm
      (fun z _ ↦ gap_range k hm X (accepts k f Y) z) t ht).2
    let a : Fin (2*m+1) := ⟨_,Nat.lt_succ_of_le hu⟩
    have hx (i : Fin (2*m+1)) : times (gaps k X f Y) t = i.val ↔ a = i := by rw [Fin.ext_iff]
    simp only [H,hx,Finset.sum_ite_eq,Finset.mem_univ,ite_true,nsmul_eq_mul]
    rfl
  have hs := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum (mod_size k) H hh Finset.univ
  simp only [he,Finset.card_univ,Fintype.card_fin] at hs
  simpa only [weightedCost,addPrice,adder] using hs

end Mini.Remix.Roll.Wet.Public.Slope.Gates

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

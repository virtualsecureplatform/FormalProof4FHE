import FormalProof4FHE.LWE.GSWOneCircularNativeMeasureWeight

/-! # Circular security and a fixed nonempty parity -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)

open NativeBias (uniform_average)
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativePublic (bump)
open NativePublic (run)
open NativeParity (offset offset_run)

/-! ## A full-key parity comparison with an independent bit -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "offer" => ViewObserver k
local notation "W" => width k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)

open IntervalCover.Circuit.Gates.Decode (unpack queryPoly query_eval queryCost)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "q" => modulus k
local notation "highBit" => ((modulus k / 2 : ℕ) : ZMod (modulus k))

open NativeShift (shifted shifted_gates shift_ideal)

local notation "firstRow" => NativePublic.first k
local notation "j₀" => publicColumn (native k) (n := N) (p := pub) (NativePublic.first k)
local notation "lawAt" => law k (self k)

def adjust (x : Ks) (b : Bool) : Obs :=
  slide (check x b.toNat) (Pi.single j₀ highBit)

def applyBit (x : Ks) (D : offer) (b : Bool) := shifted k D (adjust k x b)

theorem apply_law (x s : Ks) (D : offer) (b : Bool) :
    lawAt s (applyBit k x D b) =
      if b = parity x s then lawAt s D else lawAt s (NativeHalf.flip k firstRow D) := by
  have he := (NativeHalf.even_of_width (show q = 2^W by unfold modulus; rfl)
    (by unfold width scale; positivity)).1
  rw [applyBit,adjust,shifted_law,high_run he,NativeHalf.flip,shifted_law]
  rfl

theorem linked (x : Ks) (D : offer) :
    (𝔼 s, lawAt s (applyBit k x D (parity x s))) = score realView D := by
  simp only [apply_law,ite_true]
  exact real_law k D

theorem independent (x : Ks) (hx : Active x) (D : offer) :
    (𝔼 r, 𝔼 s, lawAt s (applyBit k x D (parity x r))) =
      (score realView D + score realView (NativeHalf.flip k firstRow D))/2 := by
  rw [Finset.expect_comm,← real_law,← real_law,← Finset.expect_add_distrib,Finset.expect_div]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [parity_fair x hx (fun b ↦ lawAt s (applyBit k x D b))]
  change (lawAt s (applyBit k x D false) + lawAt s (applyBit k x D true))/2 =
    (lawAt s D + lawAt s (NativeHalf.flip k firstRow D))/2
  rw [apply_law,apply_law]
  cases parity x s <;> simp [add_comm]

theorem half_eq (x : Ks) (hx : Active x) (D : offer) :
    NativeHalf.gap k firstRow D = 2 * link k (self k) (parity x) (applyBit k x D) := by
  rw [NativeHalf.gap,link,linked,independent k x hx,
    show ∀ u v : ℝ, u-(u+v)/2=(u-v)/2 by intros; ring,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

theorem apply_budget (P : Polynomial ℕ) (x : Ks) (D : offer) (hd : Mixture S D (P.eval k))
    (b : Bool) : Mixture S (applyBit k x D b) ((queryPoly P).eval k) :=
  shifted_gates k P D hd _

end

/-! ## The parity of any one nonempty subset suffices -/

section

open NativeShift (shifted shifted_gates)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
abbrev Subsets := ∀ k, Bits (dimension k)

theorem measure_partition (x : Subsets) : Partition (I := fun k ↦ Fin (dimension k + 1))
    (fun k ↦ measure (x k)) := by
  refine ⟨size,size+1,Eventually.of_forall fun k ↦ ?_⟩
  rw [Polynomial.eval_add,Polynomial.eval_one,Fintype.card_fin,size_eq]
  exact ⟨le_rfl,measure_cell (x k)⟩

theorem measurement_secure {Z : Marks} (hz : Hides Z) (x : Subsets) (P : Polynomial ℕ)
    (D : ∀ k, Fin (dimension k+1) → ViewObserver k) (hd : Budget P D) :
    negligible (fun k ↦ ENNReal.ofReal (link k (Z k) (measure (x k)) (D k))) :=
  (labels hz _ (measure_partition x) P D hd).2

/-- Both branches use the genuine distribution with the same public rows and controls.
One bit comes from the actual secret or from a second independent binary string. -/
def Secure (Z : Marks) (x : Subsets) :=
  ∀ (P : Polynomial ℕ) (D : ∀ k, Bool → ViewObserver k), Budget P D →
    negligible (fun k ↦ ENNReal.ofReal (link k (Z k) (parity (x k)) (D k)))

theorem parity_secure {Z : Marks} (hz : Hides Z) (x : Subsets) : Secure Z x := by
  intro P D hd
  exact measurement_secure hz x P (fun k c ↦ D k (low c.val)) (fun k _ ↦ hd k _)

theorem zero_secure (hl : Hard dimension) (x : Subsets) : Secure 0 x :=
  parity_secure (zero_hides hl) x

theorem circular_of_parity (hl : Hard dimension) (x : Subsets)
    (hx : ∀ᶠ k in atTop, Active (x k)) (h : Secure self x) : Circular := by
  apply (NativeHalf.circular_iff_first hl).mpr
  intro P D hd
  have hh := h (queryPoly P) (fun k ↦ applyBit k (x k) (D k))
    (fun k ↦ apply_budget k P _ _ (hd k))
  refine negligible_of_eventuallyLE ?_ (scaled 2 hh)
  filter_upwards [hx] with k hk
  rw [half_eq k (x k) hk,Polynomial.eval_ofNat,Nat.cast_ofNat]

theorem circular_iff (hl : Hard dimension) (x : Subsets)
    (hx : ∀ᶠ k in atTop, Active (x k)) : Circular ↔ Secure self x :=
  ⟨fun hc ↦ parity_secure (self_hides hl hc) x,circular_of_parity hl x hx⟩

def all : Subsets := fun _ _ ↦ true

theorem active_all (k : ℕ) : Active (all k) := by
  have hn : 0 < dimension k := by rw [dim_formula]; positivity
  exact ⟨⟨0,hn⟩,rfl⟩

theorem circular_iff_total (hl : Hard dimension) : Circular ↔ Secure self all :=
  circular_iff hl all (Eventually.of_forall active_all)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeMeasure

import FormalProof4FHE.LWE.GSWOneCircularActiveMarkersReports

/-! # Adaptive reads of the original markers with unrestricted report count -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe blank)
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeBias (uniform_average iid_average)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

open NativePublic (run)
open NativeParity (accept)
open Tangent.Clique.Direct
open NativeShift (shifted shifted_gates shift_ideal)
open MaskCoins (stamp phase signal assign assign_at assign_out coins coins_at)
open StoredParity.Circuit (Circular)
open NativeMoment (Free size_free positions positions_mem vary unchanged abs_power free_card
  Covers integrate_sign image_covers reserve order valid)
open ShiftReports (vote)
open ZeroLeaves (Supported)
open MaskCoins (read draw reader correction)
open NativeWord (ones)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open ActiveShift (leave Good)

/-! ## The original fresh game with adaptive requests for actual markers -/

section

variable (k : ℕ) {b l u h : ℕ} {δ : ℝ}
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "rawTest" D:arg => liftObserver (native k) (dimension k) (publicSamples k) D
local notation "S" => StoredParity.Circuit.wires k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "fee" => (1/2:ℝ)^k
local notation "Pool" => Fin l ↪ Fin (dimension k)

local notation "Entry" => Fin (dimension k)
local notation "Coins" => Bits l

local notation "Marks" => Fin l ↪ Fin (count k)
local notation "rsv" => NativeMoment.reserve k
theorem raw (L : Pool) (p : Entry) (J : Marks) (D : offer) (s : Ks) (w : Coins) :
    (rawTest (build k L p J D (s p) w)) = reader k L p J D s w := by
  funext X
  change D (mapView k L p J (s p) w (save X)) = _
  rw [map_eq]
  simp only [unpack,readView_storeTranscript,reader,liftObserver,MaskCoins.correction]

theorem bound {a t : ℕ}
    (he : ZeroLeaves.Price k (charge.eval k+a+(charge.eval k+t)+1) δ)
    (hu : rsv ≤ N) (L : Pool) (p : Entry) (hp : p ∉ Set.range L) (J : Marks)
    (D : offer) (hd : Mixture S D a) (hr : Reads k L p J (leave k) t D) :
    NativeProtocol.realGap k D ≤ δ + δ + (fee + fee) := by
  obtain ⟨E,ht,hs⟩ := hr
  have ha := ActiveShift.compare k he hu L (fun s r ↦ phase k L s r + correction k p J s r)
    (fun y ↦ ActiveShift.corrected k L y p hp J)
    (report k L p J E) (le_refl (leave k)) (test_size k L p J E ht)
    (build k L p J D) (reader_size k L p J D hd) (stable k L p hp J D E hs)
    (fun s ↦ s p) (ActiveShift.exterior k L p hp)
  refine (MarkerReports.total_cost k L p hp J D).trans ?_
  simp only [ControlRequests.ideal_score,raw] at ha
  rw [Finset.expect_comm] at ha
  exact ha

end

/-! ## An unrestricted number of reports about actual marker bits -/

section

open MarkerReports (owners exterior outside)
open Operational (Reusable)
open Tangent.Clique.Direct.MaskCell.Block.Dimension (raise_dimension)
local notation "ListAt" i:arg l:arg => Fin l ↪ Fin (dimension i)

local notation "MarkersAt" i:arg l:arg => Fin l ↪ Fin (count i)

theorem original (hl : Hard dimension) (P T : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ l, ∃ L : ListAt i l, ∃ p, ∃ J : MarkersAt i l,
      p ∉ Set.range L ∧ Reads i L p J (leave i) (T.eval i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,hε,he⟩ := ZeroLeaves.price hl (charge+P+(charge+T)+1)
  have hh := DiscreteGaussianTail.half_pow_negligible
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (NativeProtocol.original_gap i _))
    (negligible_ofReal_add ?_ (NativeFlip.zero_to_ideal hl P D hd))
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hε hε) (negligible_ofReal_add hh hh))
  filter_upwards [he,hr,ActiveShift.leaf_space] with i hi hx hu
  simp only [Polynomial.eval_one,Polynomial.eval_add] at hi
  obtain ⟨l,L,p,J,hp,hr⟩ := hx
  exact ENNReal.ofReal_le_ofReal (bound i hi.2 hu L p hp J _ (hd i) hr)

theorem room (c : ℕ) : ∀ᶠ i in atTop, c * leave i ≤ dimension i - 1 := by
  filter_upwards [ActiveShift.vanishing (c+1)] with i hi
  rw [Nat.add_mul,Nat.mul_add,one_mul] at hi
  omega

theorem adaptive (hl : Hard dimension) (P T : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P)
    (hr : ∀ᶠ i in atTop, ∃ d, ∃ E : StoredParity.Circuit.View i →
      (Fin (leave i) ↪ Fin (dimension i - 1)), Known i (T.eval i) E ∧
        MarkerReports.Stable i (owners i) (exterior i) (MaskCoins.markers i (owners i) d) E (D i)) :
    Reusable fresh ∧ negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  refine ⟨Operational.native_correct,original hl P (countPoly T) D hd ?_⟩
  filter_upwards [hr] with i hi
  obtain ⟨d,E,hg,hs⟩ := hi
  exact ⟨_,owners i,exterior i,MaskCoins.markers i (owners i) d,outside i,E,
    from_membership i T (Nat.sub_le _ _) E hg,hs⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ActiveMarkers

import FormalProof4FHE.LWE.GSWOneCircularLocalReserveOrdinary

/-! # A smaller prefix for the single-column comparison -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.LocalReserve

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
open NativeAux (combined mix)
open JointCompression (Close)
open FreshEntropy (reserve)

open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (smaller square_bound)
open HelperEntropy (padding high high_bound modulus_split)
open NativeHints (penalty)
open BoundedMoment
open StoredParity.Circuit.Correction.Worst.Padding.Amplify (swapE)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix.Roll.Wet (supported)
open StoredParity.Circuit.Correction.Affine.Lossy (flood)
open PairBalance (test)

open PairRaise (Pair standard inner Safe)

open InsideKey (counts countOn)

open InsideKey (assemble restrict)
open CountTails (word pick Good exponent radix bits fee)
open NativeDiagonal (probe)
open DigitSlice (layer avg addAt)
open RowColumn (panel rate branch compressed)
open FreshEntropy (atStep before)

/-! ## Reducing the full advantage with a local entropy requirement -/

section

open PairRaise (Law Valid mark signed near gap trial)
open CountTails (Reduced increase)
open InsideKey (sample quadratic)
open PrecisionGates (twoWidths twoWidths_fits)

noncomputable def cost (k d : ℕ) (ε : ℝ) :=
  (penalty k + (price k d ε + price k d ε)) + ((penalty k + ε) + (penalty k + ε))

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)

local notation "m" => atRoot k
variable (T : Finset (Fin (dimension k)))

theorem exact_gap (hk : m ≤ k) {d g : ℕ} {D : offer} {ε : ℝ}
    (h : Close k d g ε) (hD : Mixture wire D g) (ht : Fits k T d)
    {A B : Law k T} (ha : Valid k T A (mark k T)) (hb : Valid k T B 0) :
    |adv D - gap k T hk d D A B| ≤ cost k d ε := by
  refine (abs_sub_le _ (NativeHints.internalGap k T D) _).trans (add_le_add
    ((NativeHints.residual_bound k T D).trans
      (add_le_add le_rfl (ordinary k T ht h D hD))) ?_)
  rw [gap,NativeHints.internalGap]
  refine signed (I := Ks) _ _ _ _ (fun s ↦ ?_) (fun s ↦ ?_)
  · simpa only [PairRaise.signal] using near k T hk D s (h _ hD) ha
  simpa only [Pi.zero_apply,map_zero,add_zero] using near k T hk D s (h _ hD) hb

def Goal (d : ℕ) (D : offer) (δ : ℝ) :=
  ∀ hk : m ≤ k, Reduced k T hk d (radix k T.card) D
    (sample k T (quadratic k T)) (sample k T 0) δ

theorem compare (hk : m ≤ k) {d g : ℕ} {D : offer} {ε δ : ℝ}
    (h : Close k d g ε) (hD : Mixture wire D g) (ht : Fits k T d)
    (hs : Goal k T d D δ) :
    adv D ≤ (δ + fee k d) + cost k d ε := by
  have hz := InsideKey.enough k T
    (increase k T hk (NeZero.pos _) (CountTails.capacity k _) (hs hk))
  rw [trial,dite_eq_left hk] at hz
  have hx := exact_gap k T hk h hD ht
    (PairRaise.standard_valid k T (mark k T)) (PairRaise.standard_valid k T 0)
  exact (sub_le_iff_le_add'.mp (abs_le.mp hx).2).trans (add_le_add hz le_rfl)

end

theorem small (d : ℕ → ℕ) (hd : ∀ᶠ i in atTop, d i ≤ dimension i)
    {ε : ℕ → ℝ} (he : negligible (fun i ↦ ENNReal.ofReal (ε i))) :
    negligible (fun i ↦ ENNReal.ofReal (cost i (d i) (ε i))) := by
  have hp := FreshEntropy.small (negligible_ofReal_add he (CountTails.fee_small d hd))
  have hu := negligible_ofReal_add NativeHints.penalty_small he
  exact negligible_ofReal_add
    (negligible_ofReal_add NativeHints.penalty_small (negligible_ofReal_add hp hp))
    (negligible_ofReal_add hu hu)

theorem sizes (dims : ℕ → ℕ) (hd : ∀ j, dims j ≤ dimension j) :
    ∀ᶠ i in atTop, dims (atRoot i) ≤ dimension i := by
  filter_upwards [smaller] with i hi
  refine (hd _).trans ?_
  rw [Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq,
    Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hi) 5)

theorem secure (dims : ℕ → ℕ) (hd : ∀ j, dims j ≤ dimension j)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i) (hD : Small D P)
    (δ : ℕ → ℝ) (hδ : negligible (fun i ↦ ENNReal.ofReal (δ i)))
    (ht : ∀ᶠ i in atTop, ∃ T, Fits i T (dims (atRoot i)) ∧ Goal i T (dims (atRoot i)) (D i) (δ i)) :
    negligible (fun i ↦ ENNReal.ofReal
      (advantage (native i) (dimension i) (publicSamples i) (fresh i) (D i))) := by
  obtain ⟨ε,he,h⟩ := BinaryAux.transfer dims hd hl P
  have hs := sizes dims hd
  refine negligible_of_eventuallyLE ?_
    (negligible_ofReal_add (negligible_ofReal_add hδ (CountTails.fee_small _ hs)) (small _ hs he))
  filter_upwards [ht,h,smaller] with i hi hc hk
  obtain ⟨T,hu,hv⟩ := hi
  exact ENNReal.ofReal_le_ofReal (compare i T hk hc (hD i) hu hv)

end

/-! ## An explicit improvement in the prefix size -/

section

open InternalCounts (activeCount)
open PrecisionGates (twoWidths)

theorem square_budget (k : ℕ) : exponent k ≤ (k+1)^2 :=
  (Nat.mul_le_mul (log_fit k) ((Nat.log_le_self _ _).trans (log_fit k))).trans_eq (sq _).symm

theorem upper (k h : ℕ) (hh : h ≤ 2*(k+1)^2) : radix k h ≤ 4*(k+1)^2 := by
  have ha : 2*h*exponent k ≤ (2*(k+1)^2)^2 :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ hh) (square_budget k)).trans_eq (by ring)
  have hs : Nat.sqrt (2*h*exponent k) ≤ 2*(k+1)^2 := by
    rw [← Nat.lt_succ_iff,Nat.sqrt_lt]
    nlinarith
  by_cases he : 1 < Nat.sqrt (2*h*exponent k)+1
  · have hv := Nat.pow_pred_clog_lt_self 2 he
    change 2 ^ bits k h ≤ _
    change 2 ^ (bits k h).pred < _ at hv
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show bits k h ≤ (bits k h).pred+1 by cases bits k h <;> simp)
    rw [pow_succ] at hh
    omega
  rw [radix,bits,Nat.clog_of_right_le_one (b := 2) (by omega : Nat.sqrt (2*h*exponent k)+1 ≤ 1),pow_zero]
  have hp : 0 < (k+1)^2 := by positivity
  omega

theorem fewer_bits (k h : ℕ) (hk : 7 ≤ k) (hh : h ≤ 2*(k+1)^2) :
    2 * bits k h + 1 ≤ Nat.clog 2 (dimension k + 1) := by
  refine (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr ?_
  rw [Nat.mul_comm, pow_mul,Switch.Slice.Partial.Graph.Owners.Combined.Active.size_eq]
  refine Nat.lt_succ_of_le ((Nat.pow_le_pow_left (upper k h hh) 2).trans ?_)
  have ha : 16 ≤ 2*(k+1) := by omega
  exact (show (4*(k+1)^2)^2 = 16 * (k+1)^4 by ring).trans_le
    ((Nat.mul_le_mul_right _ ha).trans_eq (by ring))

def revised (k : ℕ) := bits k (activeCount k) * twoWidths (atRoot k) + 2*k

theorem halves : ∀ᶠ i in atTop, 2*revised i ≤ activeCount i := by
  filter_upwards [GridExposure.price,eventually_ge_atTop 7] with i hi hk
  change activeCount i + 3 ≤ GridExposure.seeds i at hi
  have ht := (Nat.le_add_right _ _).trans (hi.trans (GridExposure.size_limit i))
  have hb := Nat.mul_le_mul_right (twoWidths (atRoot i)) (fewer_bits i _ hk ht)
  have hd : 2*i ≤ twoWidths (atRoot i) := by
    unfold twoWidths
    have hs := square_bound i
    nlinarith
  have he := hb
  rw [add_mul,one_mul,mul_assoc] at he
  rw [revised]
  change 2 * (_ + 2*i) ≤ Nat.clog 2 (dimension i+1) * twoWidths (atRoot i) + 2*i
  omega

theorem mono (k : ℕ) {a b : ℕ} (h : a ≤ b) : bits k a ≤ bits k b :=
  Nat.clog_mono_right _ (Nat.succ_le_succ (Nat.sqrt_le_sqrt
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))))

end

/-! ## Choosing the smallest prefix satisfying the local bound -/

section

open InternalCounts (activeCount firstSet first_size)
open PrecisionGates (twoWidths twoWidths_fits)
open Operational (Reusable Through)

def candidates (k : ℕ) := (Finset.range (dimension k + 1)).filter
  fun h ↦ bits k h * twoWidths (atRoot k) + 2*k ≤ h

def least (k : ℕ) :=
  if h : (candidates k).Nonempty then (candidates k).min' h else dimension k

theorem least_le (k : ℕ) : least k ≤ dimension k := by
  unfold least
  split
  next h =>
    exact Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp
      (Finset.min'_mem _ h)).1)
  exact le_rfl

def chosen (k : ℕ) := Finset.univ.map (Fin.castLEEmb (least_le k))

theorem chosen_size (k : ℕ) : (chosen k).card = least k := by
  rw [chosen,Finset.card_map,Finset.card_univ,Fintype.card_fin]

theorem minimal (k : ℕ) {T : Finset (Fin (dimension k))} (h : Fits k T (twoWidths (atRoot k))) :
    least k ≤ T.card := by
  have hm : T.card ∈ candidates k := by
    rw [candidates,Finset.mem_filter,Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (by simpa using Finset.card_le_univ T),h⟩
  rw [least,dite_eq_left (by exact ⟨_,hm⟩)]
  exact Finset.min'_le _ _ hm

theorem quarters {x y : ℕ} (h : 2*x ≤ y) : 4*x.choose 2 ≤ y.choose 2 := by
  refine le_trans ?_ (Nat.choose_le_choose 2 h)
  have he (a : ℕ) : a.choose 2 * 2 = a * (a-1) := by
    simpa using Nat.choose_succ_right_eq a 1
  have ht := Nat.mul_le_mul_left (2*x) (show 2*(x-1) ≤ 2*x-1 by omega)
  rw [show 2*x * (2*(x-1)) = 4*(x*(x-1)) by ring,← he x,← he (2*x)] at ht
  omega

theorem chosen_ok : ∀ᶠ i in atTop,
    Fits i (chosen i) (twoWidths (atRoot i)) ∧
    2*(chosen i).card ≤ (firstSet i).card ∧
    4*(chosen i).card.choose 2 ≤ (firstSet i).card.choose 2 := by
  filter_upwards [first_size,halves] with i hs hh
  have hl : activeCount i ≤ dimension i := by
    rw [← hs]
    simpa using Finset.card_le_univ (firstSet i)
  have hm : revised i ≤ activeCount i := by omega
  have hc : revised i ∈ candidates i := by
    rw [candidates,Finset.mem_filter,Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le (hm.trans hl),
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (mono i hm)) _⟩
  have ht : (candidates i).Nonempty := ⟨_,hc⟩
  have hv : least i ∈ candidates i := by
    rw [least,dite_eq_left ht]
    exact Finset.min'_mem _ _
  have hb : 2*(chosen i).card ≤ (firstSet i).card := by
    rw [chosen_size,hs,least,dite_eq_left ht]
    exact (Nat.mul_le_mul_left _ (Finset.min'_le _ _ hc)).trans hh
  refine ⟨?_,hb,quarters hb⟩
  rw [Fits,chosen_size]
  exact (Finset.mem_filter.mp hv).2

theorem combined (hl : Hard twoWidths) :
    Reusable fresh ∧ Through fresh 14 ∧
    ((∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      ∃ δ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
        ∀ᶠ i in atTop, Goal i (chosen i) (twoWidths (atRoot i)) (D i) (δ i)) → Circular) := by
  obtain ⟨hr,ht⟩ := PrecisionGates.twoWidths_family hl
  refine ⟨hr,ht,fun h P D hD ↦ ?_⟩
  obtain ⟨δ,hδ,hg⟩ := h P D hD
  apply secure twoWidths twoWidths_fits hl P D hD δ hδ
  filter_upwards [chosen_ok,hg] with i hi hf
  exact ⟨_,hi.1,hf⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.LocalReserve

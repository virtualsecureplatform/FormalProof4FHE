import FormalProof4FHE.LWE.GSWOneCircularNativeOrbitCompare

/-! # An averaged diagonal criterion for the full fresh GSW key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit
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
open NativeSpan (mass applyRow matrix_kernel)
open NativeMeasure (adjust countAt parity applyBit law)
open LeftoverHash (binarySubsetSum)
open TFHE.NoiseBounds
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)

/-! ## Selecting a compressed batch with a true or independent label -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "mark" => stamp (native k) (publicSamples k)

local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin (dimension k) → HelperEntropy.Image k
local notation "idx" => atRoot k
local notation "M₀" => count (atRoot k)+count (atRoot k)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)
open NativeBias (Transfer shiftedView)
local notation "Coin" => Bits (dimension (atRoot k)) ×
  (Fin (M₀) → ZMod (modulus idx)) × (Fin (M₀) → ZMod (modulus idx))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Seeds" => Fin M → (Coin)
local notation "Tape" => (Low) × (Seeds) × (Tmat) × im × (Body)
open NativeBias (simulate dither)

open NativeDiagonal (draw board label)
local notation "Choice" => (Tape) → Bits (dimension k) → im → im

def select : Choice := fun u s _ ↦ label k u s

def free : Choice := fun _ _ z ↦ z

def redraw (hk : idx ≤ k) (L : Choice) : Seen := fun s ↦ do
  let u ← draw k
  let z ← $ᵗ (im)
  return save (board k hk u (L u s z) + mark s)

theorem select_score (hk : idx ≤ k) (s : Ks) (d : offer) :
    score (redraw k hk (select k) s) d = score (shiftedView k hk s (mark s)) d := by
  simp only [as_expectation,redraw,select,draw,shiftedView,SquaredBias.expectation_bind_nested,
    expectation_pure,board,label,expectation_const]

theorem free_score (hk : idx ≤ k) (s : Ks) (d : offer) :
    score (redraw k hk (free k) s) d = NativeBias.benchmark k hk (mark s) d := by
  have hh (c : Low) (x : Seeds) (T : Tmat) (e : Body) (v : im) :
      (𝔼 z, Pr[= true | d (save (simulate k hk c x T e (z + dither v) + mark s))].toReal) =
        𝔼 z, Pr[= true | d (save (simulate k hk c x T e z + mark s))].toReal :=
    Fintype.expect_equiv (Equiv.addRight (dither v)) _ _ fun _ ↦ rfl
  simp only [as_expectation,redraw,free,draw,SquaredBias.expectation_bind_nested,expectation_pure,
    board,NativeBias.benchmark,Sketch.accept,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card,← HelperEntropy.exchange]
  simp only [hh,Finset.expect_const Finset.univ_nonempty]

def chosen : Views := fun i ↦
  if h : atRoot i ≤ i then redraw i h (select i) else key i

def detached : Views := fun i ↦
  if h : atRoot i ≤ i then redraw i h (free i) else key i

def reference : Views := fun i _ ↦
  GSWOneCircular.ideal (native i) (dimension i) (publicSamples i)

theorem chosen_close (hl : Hard dimension) : Close key chosen := by
  intro P
  obtain ⟨ε,he,ht⟩ := NativeBias.transfer hl P
  refine ⟨ε,he,?_⟩
  filter_upwards [smaller,ht] with i hk hi
  intro s d hd
  rw [chosen,dite_eq_left hk,select_score]
  exact hi hk s _ d hd

theorem detached_close (hl : Hard dimension) : Close detached reference := by
  intro P
  obtain ⟨ε,he,ht⟩ := NativeBias.transfer hl P
  obtain ⟨η,hδ,hu⟩ := NativeSpan.uniform_labels hl P
  refine ⟨_,negligible_ofReal_add
    (negligible_ofReal_add he DiscreteGaussianTail.half_pow_negligible) hδ,?_⟩
  filter_upwards [smaller,ht,hu,NativeBias.capacity] with i hk hi ha hc
  intro s d hd
  rw [detached,dite_eq_left hk,free_score]
  exact NativeBias.fixed_gap i hk hc (hi hk) d hd s (ha _ hd s)

theorem circular_iff_chosen (hl : Hard dimension) : Circular ↔ Secure chosen :=
  (circular_iff hl).trans (chosen_close hl).iff

end

/-! ## The independent label has negligible squared contrast -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Store" => StoredParity.Circuit.View k
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)
open NativeBias (Transfer shiftedView)

theorem reference_point (d : offer) (Y : Store) :
    (𝔼 s, (responseDiff k d s Y)^2) ≤ (1/2:ℝ)^N := by
  let f := fun x ↦ accept (rotations k d false x Y) - accept (rotations k d true x Y)
  have he (s : Ks) : responseDiff k d s Y = NativeDiagonal.probe s f :=
    (NativeDiagonal.probe_linear s _ _).symm
  have hu (x : Ks) : |f x| ≤ 1 := by
    have hr (a : ProbComp Bool) : accept a ∈ Set.Icc (0:ℝ) 1 :=
      ⟨ENNReal.toReal_nonneg,ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one⟩
    exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (hr _).1).trans (hr _).2,
      (sub_le_self _ (hr _).1).trans (hr _).2⟩
  have hb : (𝔼 x, (f x)^2) ≤ 1 := by
    refine Finset.expect_le Finset.univ_nonempty fun x _ ↦ ?_
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hu x) 2).trans (by norm_num)
  simp only [he,Fintype.expect_eq_sum_div_card,NativeDiagonal.parseval]
  rw [← Fintype.expect_eq_sum_div_card]
  exact (div_le_div_of_nonneg_right hb (by positivity)).trans_eq (by simp [Bits])

theorem reference_bound (d : offer) :
    contrast k (reference k) d ≤ (1/2:ℝ)^N := by
  unfold contrast reference
  rw [← HelperEntropy.exchange]
  exact (Span.mono_E _ (reference_point k d)).trans_eq (expectation_const _ _)

theorem reference_secure : Secure reference := by
  intro P d hd
  refine negligible_of_le ?_ DiscreteGaussianTail.half_pow_negligible
  intro i
  apply ENNReal.ofReal_le_ofReal
  refine (reference_bound i _).trans ?_
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  rw [dim_formula]
  exact (Nat.le_succ i).trans ((Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    (Nat.le_mul_of_pos_left _ (by decide)))

theorem detached_secure (hl : Hard dimension) : Secure detached :=
  (detached_close hl).secure reference_secure

end

/-! ## The exact diagonal averages and a common expression for both labels -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "pub" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := pub)
local notation "offer" => ViewObserver k
local notation "Body" => Fin (count k) → ZMod (modulus k)
local notation "mark" => stamp (native k) (publicSamples k)

local notation "im" => HelperEntropy.Image k
local notation "Tmat" => Fin (dimension k) → HelperEntropy.Image k
local notation "idx" => atRoot k
local notation "M₀" => count (atRoot k)+count (atRoot k)
local notation "Fee" => (Fintype.card (Bits (dimension k)) : ℝ)

open NativeDiagonal (probe energy)
open NativeMeasure (Marks Hides self)
local notation "Seen" => Bits (dimension k) → ProbComp (StoredParity.Circuit.View k)
open Sketch (accept)
open NativeMeasure (randomGap fairGap)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open Tangent.Clique.Direct.Reorder.Block.Fixed (total)
open SquaredBias (expectation_sub)
open NativeMeasure (apply_law apply_budget)
open NativeBias (Transfer shiftedView)
local notation "Coin" => Bits (dimension (atRoot k)) ×
  (Fin (M₀) → ZMod (modulus idx)) × (Fin (M₀) → ZMod (modulus idx))
local notation "Low" => Matrix (Fin N) (Fin M) (ZMod (HelperEntropy.padding k))
local notation "Seeds" => Fin M → (Coin)
local notation "Tape" => (Low) × (Seeds) × (Tmat) × im × (Body)
open NativeBias (simulate dither)

open NativeDiagonal (draw board label)
local notation "Choice" => (Tape) → Bits (dimension k) → im → im
local notation "diag" => NativeDiagonal.table k
local notation "avg" => NativeOrbit.contrast k

noncomputable def coefficient (d : offer) (X : Obs) (s : Ks) :=
  NativeDiagonal.probe s (diag d X s)

theorem diff_eq (d : offer) (X : Obs) (s : Ks) :
    responseDiff k d s (save (X + mark s)) = coefficient k d X s := by
  rw [responseDiff,point,point,← NativeDiagonal.probe_linear]
  simp only [coefficient,rotations,applyBit,NativeShift.shifted,unpack,readView_storeTranscript,
    Sketch.accept,add_assoc]
  rfl

theorem common (hk : idx ≤ k) (d : offer) (L : Choice) :
    avg (redraw k hk L) d = expectation (draw k) fun u ↦
      𝔼 z, 𝔼 s, (coefficient k d (board k hk u (L u s z)) s)^2 := by
  simp only [contrast,redraw,SquaredBias.expectation_bind_nested,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,diff_eq]
  rw [← HelperEntropy.exchange]
  apply congrArg (expectation _)
  funext u
  rw [Finset.expect_comm]

theorem selected_eq (hk : idx ≤ k) (d : offer) :
    avg (chosen k) d = expectation (draw k) fun u ↦
      𝔼 s, (coefficient k d (board k hk u (label k u s)) s)^2 := by
  rw [chosen,dite_eq_left hk,common]
  simp only [select,Finset.expect_const Finset.univ_nonempty]

theorem detached_eq (hk : idx ≤ k) (d : offer) :
    avg (detached k) d = expectation (draw k) fun u ↦
      𝔼 z, NativeDiagonal.energy (diag d (board k hk u z)) / Fee := by
  rw [detached,dite_eq_left hk,common]
  apply congrArg (expectation _)
  funext u
  apply Finset.expect_congr rfl
  intro z _
  rw [Fintype.expect_eq_sum_div_card]
  rfl

noncomputable def selectionGap (d : offer) :=
  |avg (chosen k) d - avg (detached k) d|

def Stable := ∀ (P : Polynomial ℕ) (d : ∀ i, ViewObserver i), Small d P →
  negligible (fun i ↦ ENNReal.ofReal (selectionGap i (d i)))

theorem nonnegative (V : Seen) (d : offer) : 0 ≤ avg V d := by
  apply Finset.expect_nonneg
  intro s _
  exact (expectation_const _ 0).symm.le.trans (Span.mono_E _ fun Y ↦ sq_nonneg _)

theorem circular_iff_stable (hl : Hard dimension) : Circular ↔ Stable := by
  rw [circular_iff_chosen hl]
  constructor
  · intro h P d hd
    refine negligible_of_le ?_
      (negligible_ofReal_add (h P d hd) (detached_secure hl P d hd))
    intro i
    apply ENNReal.ofReal_le_ofReal
    simpa only [selectionGap,abs_of_nonneg (nonnegative i _ _)] using
      abs_sub (contrast i (chosen i) (d i)) (contrast i (detached i) (d i))
  intro h P d hd
  refine negligible_of_le ?_
    (negligible_ofReal_add (h P d hd) (detached_secure hl P d hd))
  intro i
  apply ENNReal.ofReal_le_ofReal
  exact sub_le_iff_le_add.mp (le_abs_self _)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeOrbit

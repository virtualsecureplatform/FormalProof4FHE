import FormalProof4FHE.LWE.GSWOneCircularNativeBitPair

/-! # Security with a choice of observer based on auxiliary information -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeBit
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (observe)
open Extrapolate (score)

open NativePad (length base hint test rate)
open NativeUnit (unitAt displacement)
open NativeBias (uniform_average)
open Mini.Remix (atRoot smaller)

/-! ## Public choices and side information about the auxiliary string -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "Half" => (1/2:ℝ)^k
local notation "scaleOK" => (atRoot k ≤ k)

open NativeDouble (extracted)
open NativeSpan (tableRank)

abbrev Policy := Kp → (Cmat) → Fin N × Observer k

def Fits (p : Policy k) (r : ℕ) :=
  ∀ t C z, Mixture (StoredParity.Circuit.wires k) ((p t C).2 z) r

noncomputable def table (p : Policy k) (s : Ks) (t : Kp) (C : Cmat) (h : V) :=
  target k (p t C).1 (p t C).2 s h

/-- A sufficient budget for using side information about the pad.
There is no charge for using the public matrix or the filled vector. -/
def Admits (p : Policy k) := ∀ s, tableRank (table k p s) ≤ NativeDouble.room k

theorem labeled {L : Type} [Fintype L] (a : Kp → L) (ha : Fintype.card L ≤ NativeDouble.room k)
    (p : L → (Cmat) → Fin N × Observer k) :
    Admits k (fun t C ↦ p (a t) C) := by
  intro s
  let B := fun q : ((Cmat) × (V)) ↦ fun l : L ↦
    target k (p l q.1).1 (p l q.1).2 s q.2
  exact (NativeProtocol.pull_rank B id a).trans ((Matrix.rank_le_card_width _).trans ha)

theorem public_admits (p : (Cmat) → Fin N × Observer k) :
    Admits k (fun _ C ↦ p C) :=
  labeled k (fun _ ↦ ()) (by rw [Fintype.card_unit]; unfold NativeDouble.room; exact Nat.one_le_two_pow)
    (fun _ ↦ p)

/-- Positive acceptance on an even word and negative acceptance on
an odd word. Only the vector with the selected bit set to one reaches
the observer and the converter. -/
noncomputable def correlation (p : Policy k) :=
  𝔼 s : Ks, 𝔼 t : Kp, 𝔼 C : (Cmat), response k (p t C).1 (p t C).2 s t C

noncomputable def reference (p : Policy k) :=
  𝔼 t : Kp, 𝔼 C : (Cmat), 𝔼 h : V,
    if even k (p t C).1 h then pairGap k (p t C).1 (p t C).2 (h + unitAt (p t C).1) else 0

theorem reference_eq (p : Policy k) :
    reference k p = 𝔼 s : Ks, 𝔼 t : Kp, 𝔼 C : (Cmat), 𝔼 h : V, table k p s t C h := by
  rw [reference]
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun C _ ↦ ?_
  conv_rhs => rw [Finset.expect_comm]
  exact (target_pairs k (p t C).1 (p t C).2).symm

theorem uniform_table (hk : 4 ≤ k) (p : Policy k) (hp : Admits k p) (s : Ks) :
    |(𝔼 t : Kp, 𝔼 C : (Cmat), table k p s t C (hint k C t s)) -
      (𝔼 t : Kp, 𝔼 C : (Cmat), 𝔼 h, table k p s t C h)| ≤ Half :=
  extracted k hk (fun _ ↦ table k p s)
    ⟨fun _ ↦ hp s, fun _ _ _ h ↦ target_bound k _ _ s h⟩ 0 s

theorem comparison (hk : scaleOK) (hk' : 4 ≤ k) (p : Policy k) (hp : Admits k p) :
    |correlation k p - reference k p| ≤ rate k + Half := by
  rw [correlation,reference_eq]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_
    (uniform_average _ _ (uniform_table k hk' p hp)))
  exact uniform_average _ _ fun s ↦ uniform_average _ _ fun t ↦ uniform_average _ _ fun C ↦
    response_bound k hk hk' (p t C).1 (p t C).2 s t C

def Secure (p : ∀ i, Policy i) :=
  negligible (fun i ↦ ENNReal.ofReal |correlation i (p i)|)

theorem secure_iff (p : ∀ i, Policy i) (hp : ∀ᶠ i in atTop, Admits i (p i)) :
    Secure p ↔ negligible (fun i ↦ ENNReal.ofReal |reference i (p i)|) := by
  apply NativeDouble.change_score
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add NativePad.rate_small
    DiscreteGaussianTail.half_pow_negligible)
  filter_upwards [smaller,eventually_ge_atTop 4,hp] with i hi hk hh
  exact ENNReal.ofReal_le_ofReal (comparison i hi hk (p i) hh)

end

/-! ## From circular security to one omitted hint bit with side information -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Kp" => Bits (length k)
local notation "V" => Fin (dimension k) → ZMod (base k)
local notation "Cmat" => Fin (length k) → Fin (dimension k) → ZMod (base k)
local notation "offer" => ViewObserver k
local notation "pub" => publicSamples k
local notation "realView" => GSWOneCircular.real (native k) N pub (fresh k)
local notation "idealView" => GSWOneCircular.ideal (native k) N pub

open IntervalCover.Circuit.Gates.Decode (queryPoly)
attribute [local instance] NativeFlip.dim_ne

def bitShift (d : offer) (i : Fin N) := translated k d (unitAt i)

theorem bit_small (d : offer) (P : Polynomial ℕ)
    (hd : Mixture (StoredParity.Circuit.wires k) d (P.eval k)) (i : Fin N) :
    Mixture (StoredParity.Circuit.wires k) (bitShift k d i) ((queryPoly P).eval k) :=
  NativeShift.shifted_gates k P d hd _

noncomputable def difference (d : offer) (i : Fin N) :=
  score realView (bitShift k d i) - score realView d

theorem difference_bound (d : offer) (i : Fin N) :
    |difference k d i| ≤ |score realView (bitShift k d i) - score idealView (bitShift k d i)| +
      |score realView d - score idealView d| := by
  rw [difference,bitShift,translated,NativeShift.shift_ideal,abs_sub_comm (score realView d)]
  exact abs_sub_le _ _ _

theorem difference_secure (hl : Hard dimension) (hc : Circular) (P : Polynomial ℕ)
    (d : ∀ j, ViewObserver j) (hd : Small d P) (i : ∀ j, Fin (dimension j)) :
    negligible (fun j ↦ ENNReal.ofReal |difference j (d j) (i j)|) := by
  have h : Small (fun j ↦ bitShift j (d j) (i j)) (queryPoly P) :=
    fun j ↦ bit_small j _ P (hd j) _
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (difference_bound j _ _))
    (negligible_ofReal_add (NativeFlip.real_to_ideal hl hc _ _ h)
      (NativeFlip.real_to_ideal hl hc _ _ hd))

theorem worst (p : Policy k) {r : ℕ} (hp : Fits k p r) :
    ∃ (d : offer) (i : Fin N), Mixture (StoredParity.Circuit.wires k) d r ∧
      |reference k p| ≤ |difference k d i| := by
  let F := fun u : Kp × ((Cmat) × (V)) ↦
    |difference k ((p u.1 u.2.1).2 u.2.2) (p u.1 u.2.1).1|
  obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  refine ⟨_,(p u.1 u.2.1).1,hp u.1 u.2.1 u.2.2,?_⟩
  unfold reference
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun t _ ↦
    (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun C _ ↦
      (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun h _ ↦ ?_)))
  split
  · exact hu (t,C,h + unitAt (p t C).1) (Finset.mem_univ _)
  simpa only [abs_zero] using (abs_nonneg (difference k ((p u.1 u.2.1).2 u.2.2) (p u.1 u.2.1).1))

theorem secure_of_circular (hl : Hard dimension) (hc : Circular) (P : Polynomial ℕ)
    (p : ∀ i, Policy i) (hp : ∀ i, Fits i (p i) (P.eval i))
    (ha : ∀ᶠ i in atTop, Admits i (p i)) : Secure p := by
  choose d j hd hj using fun i ↦ worst i (p i) (hp i)
  exact (secure_iff p ha).mpr (negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal (hj i))
    (difference_secure hl hc P d hd j))

def fixed (d : offer) (i : Fin N) : Policy k := fun _ _ ↦ (i,fun _ ↦ d)

theorem fixed_admits (d : offer) (i : Fin N) : Admits k (fixed k d i) :=
  public_admits k (fun _ ↦ (i,fun _ ↦ d))

theorem fixed_eq (d : offer) (i : Fin N) :
    reference k (fixed k d i) = (1/2:ℝ) * difference k d i := by
  have he (h : V) : (if even k i h then pairGap k i (fun _ ↦ d) (h+unitAt i) else 0) =
      (if even k i h then (1:ℝ) else 0) * difference k d i := by
    split <;> simp [pairGap,difference,bitShift]
  change (𝔼 _t : Kp, 𝔼 _C : (Cmat), 𝔼 h : V,
    if even k i h then pairGap k i (fun _ ↦ d) (h+unitAt i) else 0) = _
  rw [Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty,
    ← balanced k i,Finset.expect_mul]
  exact Finset.expect_congr rfl fun h _ ↦ he h

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeBit

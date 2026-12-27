import FormalProof4FHE.LWE.GSWOneCircularInsideRowsLabels

/-! # An adaptive comparison inside one set of secret positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.InsideRows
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
open NativeHints (penalty)
open SpareColumns (Limited Plan Valid piece pieces report reject)
open ProjectedEvents (bill)
open Mini.Remix (atRoot smaller)
open NativeHints (record restore)
open ColumnEnergy (Witness allowance)
open NativePublic (run)
open SpareEvents (centeredAt)
open ErasedRows (Off)
open SpareColumns (Missed)
open TFHE.NoiseBounds

/-! ## Fixed-secret error with an arbitrary exterior and short label -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))

local notation "phaseOf" => Bits (dimension k) → Affine.Body k

local notation "powK" => (2:ℝ)^dimension k

variable {h : ℕ}

variable {d : ℕ} {J : Type}
local notation "mid" => run (fresh k)

local notation "space" t:arg => Fin t → ZMod (modulus k)
local notation "rawT" => liftObserver (native k) (dimension k) (publicSamples k)

local notation "RowsAt" h:arg => HelperEntropy.Observation k →
  (Fin (count k) × Fin (width k)) → Option (Limited (dimension k) h)
local notation "digits" => ((count k * width k : ℕ) : ℝ)

variable {L : Type} [Fintype L]
local notation "types" => (Fintype.card L : ℝ)

local notation "out" T:arg => NativeHints.Label k T

local notation "folded" T:arg a:arg s:arg => (NativeHints.record k T s,a s)

def Usable (T : Rows) (D : offer) (d h : ℕ) :=
  ∃ u : RowsAt h, Local k T u ∧ Witness k d (rawT D) u

noncomputable def rate (t d h : ℕ) (m : ℝ) :=
  penalty k + digits * (m * (1/2:ℝ)^h) +
    Real.sqrt (m * (4 * allowance k d h) / (2:ℝ)^t)

theorem cancel (T : Rows) (x : ℝ) :
    (Fintype.card ((out T) × L) : ℝ) * x / powK = types * x / (2:ℝ)^T.card := by
  have ht : T.card ≤ N := by simpa using T.card_le_univ
  rw [Fintype.card_prod,Nat.cast_mul,ProjectedEvents.space]
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  calc
    _ = types * x * ((2:ℝ)^(N-T.card) * 2^T.card) := by ring
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel ht]

theorem first (T : Rows) (a : Ks → L) (D : out T × L → offer)
    (hu : ∀ l, Usable k T (D l) d h) (V : phaseOf) :
    (𝔼 s, |centeredAt k s (V s) (rawT (D (folded T a s)))|) ≤ rate k T.card d h types := by
  unfold Usable at hu
  choose u hl hw using hu
  have ht := ColumnEnergy.compare k (fun s ↦ folded T a s) (fun l ↦ rawT (D l)) u hw V
  rw [cancel k T] at ht
  exact ht.trans (add_le_add (add_le_add le_rfl (many k T a u hl)) le_rfl)

theorem score_eq (s : Ks) (v : Y) (D : offer) :
    score (InternalCounts.sample k s v) D = mid s (0,v) (rawT D) :=
  NativeOrbit.law_eq k (fun _ ↦ (0,v)) s D

theorem second (T : Rows) (a : Ks → L) (D : out T × L → offer)
    (hu : ∀ l, Usable k T (D l) d h) (V Z : phaseOf) :
    (𝔼 s, |score (InternalCounts.sample k s (V s)) (D (folded T a s)) -
      score (InternalCounts.sample k s (Z s)) (D (folded T a s))|) ≤
      2 * rate k T.card d h types := by
  simp only [score_eq]
  rw [two_mul]
  refine le_trans ?_ (add_le_add (first k T a D hu V) (first k T a D hu Z))
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold SpareEvents.centeredAt
  rw [abs_sub_comm (mid s (0,Z s) _)]
  exact abs_sub_le _ _ _

end

/-! ## An internal comparison for arbitrary exterior views -/

section

variable (k : ℕ)
local notation "offer" => ViewObserver k
local notation "Store" => StoredParity.Circuit.View k
local notation "Label" => Bits (dimension k) → HelperEntropy.Observation k

local notation "Rows" => Finset (Fin (dimension k))

variable {h : ℕ}

variable {d : ℕ} {J : Type}

local notation "digits" => ((count k * width k : ℕ) : ℝ)

variable {L : Type} [Fintype L]

local notation "out" T:arg => NativeHints.Label k T

local notation "loan" r:arg => ((dimension k : ℝ) + 1)^r

def Access (T : Rows) (D : offer) (d h : ℕ) :=
  ∀ y : Store, Usable k T (NativeAux.combined k (InternalCounts.active k T) D y) d h

theorem close (r : ℕ) (T : Rows) (D : offer) (ha : Access k T D d h) :
    InternalCounts.closeAt k T r D (2 * rate k T.card d h (loan r)) := by
  intro C V
  let B : out T × BinaryAux.Image k r → offer := fun l ↦
    NativeAux.combined k (InternalCounts.active k T) D (V l.1 l.2)
  have ht := second k T (BinaryAux.code C) B (fun l ↦ ha (V l.1 l.2))
    (NativeHints.upperPart k T) (fun _ ↦ 0)
  have he : (Fintype.card (BinaryAux.Image k r) : ℝ) = loan r := by
    simp [BinaryAux.Image]
  rw [he] at ht
  exact ht

def Fits (t d h r : ℕ) :=
  digits * (loan r * (1/2:ℝ)^h) ≤ (1/2:ℝ)^k ∧
    loan r * (4 * allowance k d h) * (2:ℝ)^(2*k) ≤ (2:ℝ)^t

noncomputable def bound := 2 * (penalty k + (1/2:ℝ)^k + (1/2:ℝ)^k)

theorem cap {t r : ℕ} (ha : Fits k t d h r) : 2 * rate k t d h (loan r) ≤ bound k := by
  obtain ⟨ha,hb⟩ := ha
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  refine add_le_add (add_le_add le_rfl ha) ?_
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [← pow_mul,mul_comm k 2,div_pow,one_pow]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    (hb.trans_eq (one_mul _).symm)

theorem comparison {r : ℕ} (T : Rows) {D : offer}
    (ha : Access k T D d h) (hr : Fits k T.card d h r) :
    InternalCounts.closeAt k T r D (bound k) :=
  fun C V ↦ (close k r T D ha C V).trans (cap k hr)

end

/-! ## The original game with arbitrary access outside a chosen set -/

section

local notation "Adv" k:arg d:arg =>
  advantage (native k) (dimension k) (publicSamples k) (fresh k) d

local notation "Sets" i:arg => Finset (Fin (dimension i))

def Eligible (dims : ℕ → ℕ) (D : ∀ i, ViewObserver i) :=
  ∀ᶠ i in atTop, ∃ (T : Sets i) (d h : ℕ),
    FreshEntropy.reserve i (dims (atRoot i)) ≤ T.card ∧
    Fits i T.card d h (dims (atRoot i)) ∧ Access i T (D i) d h

theorem decay : negligible (fun i ↦ ENNReal.ofReal (bound i)) := by
  have ht := DiscreteGaussianTail.half_pow_negligible
  have hh := negligible_ofReal_add (negligible_ofReal_add NativeHints.penalty_small ht) ht
  simp only [bound,two_mul]
  exact negligible_ofReal_add hh hh

theorem security (dims : ℕ → ℕ) (hd : ∀ i, dims i ≤ dimension i)
    (hl : Hard dims) (P : Polynomial ℕ) (D : ∀ i, ViewObserver i)
    (hD : Small D P) (ha : Eligible dims D) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply InternalCounts.security dims hd hl P D hD bound decay
  filter_upwards [ha] with i hi
  obtain ⟨T,d,h,ht,hr,hf⟩ := hi
  exact ⟨T,ht,comparison i T hf hr⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.InsideRows

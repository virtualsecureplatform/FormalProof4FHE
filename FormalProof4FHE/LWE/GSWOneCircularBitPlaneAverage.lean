import FormalProof4FHE.LWE.GSWOneCircularShiftBoundsCandidates

/-! # Resampling a single actual mask bit across an entire GSW column -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.BitPlane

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

open Sketch (accept)
open NativeHints (proxy_body erase_lower)

open NativeBlock (Price Apart)
open AdaptiveOmission (Stable flag)
open IntervalCover.Circuit.Gates.Decode (queryPoly)

open NativeHints (upper_pair upper_public upper_elsewhere internal)
open OmissionTests (Criterion eligible chance)
open ReadGates (work)
open NativeAdaptive (counter)

open DigitSlice (draw addAt maskAt slice coefficient)
open NativeDiagonal (energy energy_rank energy_mean)
open IntervalBits (bitAt bit_add toggle other frame mass)

/-! ## Changing a single chosen bit without carrying into the next one -/

section

variable (k : ℕ)
local notation "Q" => ZMod (modulus k)

local notation "W" => width k

local notation "z" => (2 : ZMod (modulus k))

theorem upper (a u : Q) {j : ℕ} (hj : j < W) :
    bitAt k (a + z^(j+1)*u) j = bitAt k a j := by
  have he (v : ℕ) : bitAt k (a + z^(j+1)*(v:Q)) j = bitAt k a j := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
      rcases (Nat.succ_le_of_lt hj).eq_or_lt with hh|hh
      · have hz : z^(j+1) = 0 := by
          rw [show j+1 = W from hh,show z = ↑(2:ℕ) by simp,← Nat.cast_pow]
          rw [← (show modulus k = 2^W by unfold modulus; rfl)]
          exact ZMod.natCast_self (modulus k)
        simp [hz]
      rw [bit_add k _ hh hj,Nat.testBit_two_pow_add_gt (show j < j+1 by omega)]
      exact ih
  simpa only [ZMod.natCast_zmod_val] using he u.val

def step (j : ℕ) (hot x : Bool) : Q :=
  if x then if hot then -(z^j) else z^j else 0

theorem cold (a : Q) {j : ℕ} (hj : j < W) (h : bitAt k a j = true) :
    bitAt k (a - z^j) j = false := by
  have he := toggle k (a-z^j) hj
  rw [sub_add_cancel,h] at he
  simpa using he.symm

theorem keep (a : Q) (x : Bool) {j t : ℕ} (hj : j < W) (ht : t < W) (hne : t ≠ j) :
    bitAt k (a + step k j (bitAt k a j) x) t = bitAt k a t := by
  cases x
  · simp [step]
  cases he : bitAt k a j
  · exact other k a hj ht he hne
  have hh := other k (a-z^j) hj ht (cold k a hj he) hne
  rw [sub_add_cancel] at hh
  change bitAt k (a + -(z^j)) t = _
  rw [← sub_eq_add_neg]
  exact hh.symm

end

/-! ## An equivalent average in which only one bit of each mask word changes -/

section

variable (k : ℕ)
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Pos" => Fin (dimension k)

local notation "W" => width k

local notation "z" => (2 : ZMod (modulus k))

local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k

/-- The other columns and every other bit of this column are fixed. -/
def Varies (c : Cols) (j : ℕ) (A : Masks) :=
  ∀ x x' i d (t : Fin W), ¬ (d = c ∧ t.val = j) →
    bitAt k (A x i d) t.val = bitAt k (A x' i d) t.val

def signed (j : ℕ) (a : V) (x : Ks) (u : V) : V :=
  fun i ↦ z^(j+1)*u i + step k j (bitAt k (a i) j) (x i)

def carry (j : ℕ) (a : V) (x : Ks) : V :=
  fun i ↦ if bitAt k (a i) j && x i then 1 else 0

theorem shift (j : ℕ) (a : V) (x : Ks) (u : V) :
    signed k j a x (u + carry k j a x) = draw k j x u := by
  funext i
  cases hx : x i <;> cases he : bitAt k (a i) j <;>
    simp [signed,draw,step,carry,binaryEmbed,hx,he,pow_succ] <;> ring

def table (c : Cols) (j : ℕ) (A : Mask) (u : V) (x : Ks) : Mask :=
  A + maskAt k c (signed k j (fun i ↦ A i c) x u)

theorem fixed (c : Cols) {j : ℕ} (hj : j < W) (A : Mask) (u : V) (x : Ks)
    (i : Pos) (d : Cols) (t : Fin W) (h : ¬ (d = c ∧ t.val = j)) :
    bitAt k (table k c j A u x i d) t.val =
      bitAt k ((A + maskAt k c (z^(j+1) • u)) i d) t.val := by
  by_cases hd : d = c
  · subst d
    simp only [table,Matrix.add_apply,maskAt,signed,Pi.single_eq_same,Pi.smul_apply,smul_eq_mul,
      ← add_assoc]
    have he := BitPlane.keep k (A i c + z^(j+1)*u i) (x i) hj t.isLt
      (fun ht ↦ h ⟨rfl,ht⟩)
    rw [upper k _ _ hj] at he
    exact he
  simp [table,maskAt,Pi.single_eq_of_ne hd]

theorem varies (c : Cols) {j : ℕ} (hj : j < W) (A : Mask) (u : V) :
    Varies k c j (table k c j A u) :=
  fun x y i d t h ↦ (fixed k c hj A u x i d t h).trans (fixed k c hj A u y i d t h).symm

theorem average_eq (F : Fun) (c : Cols) (j : ℕ) (A : Mask) (v : Y) (x : Ks) :
    slice k F c j (A,v) x = 𝔼 u, layer k j
      (fun b ↦ F (table k c j A u x,v + Pi.single c b)) 0 := by
  unfold slice
  let a := fun i ↦ A i c
  apply Fintype.expect_equiv (Equiv.addRight (carry k j a x))
  intro u
  simp only [Equiv.coe_addRight,table,show (fun i ↦ A i c) = a from rfl,shift]
  rfl

end

/-! ## Walsh energy for an actual column of mask bits -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Ks" => Bits (dimension k)
local notation "Y" => StoredParity.Circuit.Correction.Affine.Body k
local notation "Q" => ZMod (modulus k)
local notation "Cols" => Fin (count k)
local notation "Mask" => PlantedMasks.Mask k
local notation "Keys" => (Fintype.card (Bits (dimension k)) : ℝ)

local notation "W" => width k

local notation "z" => (2 : ZMod (modulus k))

local notation "V" => Fin (dimension k) → ZMod (modulus k)
local notation "Fun" => HelperEntropy.Observation k → ℝ
local notation "Replies" => Bits (dimension k) → StoredParity.Circuit.Correction.Affine.Body k
local notation "Masks" => Bits (dimension k) → PlantedMasks.Mask k

def Flat (F : Fun) (c : Cols) (j : ℕ) (L : ℝ) :=
  ∀ A : Masks, Varies k c j A → ∀ v : Replies, energy (fun s x ↦ F (A x,v s)) ≤ L

theorem slice_bound (F : Fun) (c : Cols) {j : ℕ} (hj : j < W)
    {L : ℝ} (h : Flat k F c j L) (A : Mask) (y : Replies) :
    energy (fun s x ↦ slice k F c j (A,y s) x) ≤ L := by
  have ha (u : V) (b : Q) : energy (fun s x ↦ avg k (j+1)
      (fun a ↦ F (table k c j A u x,y s + Pi.single c a)) b) ≤ L := by
    let r₀ (r : Q) (s : Ks) : Y := y s + Pi.single c (b+z^(j+1)*r)
    have hh := fun r ↦ h (table k c j A u) (varies k c hj A u) (r₀ r)
    have hh' := energy_mean (fun r s x ↦ F (table k c j A u x,r₀ r s)) hh
    unfold DigitSlice.avg
    exact hh'
  simp only [average_eq,DigitSlice.layer_half]
  exact energy_mean _ (fun u ↦ DigitSlice.half_energy k _ _ (ha u 0) (ha u _))

theorem selected (F : Fun) (c : Cols) {j : ℕ} (hj : j < W)
    {L : ℝ} (h : Flat k F c j L) (v : Replies) :
    ∑ s, (coefficient k F s c j (v s))^2 ≤ L := by
  unfold coefficient
  refine (Finset.sum_le_sum (s := Finset.univ) (fun s _ ↦
    HelperEntropy.square_mean Finset.univ_nonempty
      (fun A ↦ DigitSlice.weight k F s c j (frame k s (v s) A)))).trans ?_
  rw [← Finset.expect_sum_comm]
  exact Finset.expect_le Finset.univ_nonempty fun A _ ↦
    slice_bound k F c hj h A (fun s ↦ binaryEmbed s ᵥ* A + v s)

theorem room {b h : ℕ} (hb : b + 2*h ≤ N) :
    (2:ℝ)^b ≤ ((1/2:ℝ)^h)^2 * Keys := by
  have hc : Keys = (2:ℝ)^N := by simp
  rw [hc,← pow_mul,div_pow,one_pow,one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity),← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

theorem envelope (F : Fun) (c : Cols) {j : ℕ} (hj : j < W)
    {b h : ℕ} (hb : b + 2*h ≤ N) (hf : Flat k F c j ((2:ℝ)^b)) :
    ∃ a : Ks → ℝ, (𝔼 s, a s) ≤ (1/2:ℝ)^h ∧ ∀ s,
      0 ≤ a s ∧ ∀ v, |coefficient k F s c j v| ≤ a s := by
  choose v _ hv using fun s ↦ Finset.exists_max_image Finset.univ
    (fun x ↦ |coefficient k F s c j x|) Finset.univ_nonempty
  let a (s : Ks) := |coefficient k F s c j (v s)|
  refine ⟨a,?_,fun s ↦ ⟨abs_nonneg _,fun x ↦ hv s x (Finset.mem_univ _)⟩⟩
  apply le_of_sq_le_sq _ (by positivity)
  refine (HelperEntropy.square_mean Finset.univ_nonempty a).trans ?_
  simp only [Fintype.expect_eq_sum_div_card,a,sq_abs]
  exact (div_le_iff₀ (by positivity : 0 < Keys)).mpr
    ((selected k F c hj hf v).trans (room k hb))

end

end FormalProof4FHE.LWE.GSWOneCircular.BitPlane

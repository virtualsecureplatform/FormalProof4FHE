import FormalProof4FHE.LWE.GSWOneCircularQuadraticCoverSecurity

/-! # Smooth mask-selected measurements of the entire fresh response -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.QuadraticMeasurements
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow observe blank)
open Extrapolate (score)

open NativeBias (uniform_average iid_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller square_bound poly_mono index_negligible)
open HelperEntropy (padding modulus_split high)
open LeftoverHash (binarySubsetSum)

open DifferencePrice (total)
open QuadraticSpace (embed square cross freshAt average)
open ResponseEnergy (rate)
open QuadraticCover (Cover Compact)
open QuadraticKernel (error)

/-! ## Equal grid cells give a bound on cyclic distance -/

section

variable {q : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "mag" => LatticeCrypto.centeredRepr

def bin {m : ℕ} (hm : 0 < m) (x : Q) : Fin m :=
  ⟨m*x.val/q,(Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
    (Nat.mul_lt_mul_of_pos_left x.val_lt hm)⟩

theorem close_of_le {m : ℕ} (hm : 0 < m) (x y : Q) (h : bin hm x = bin hm y)
    (hle : y.val ≤ x.val) : m*(mag (x-y)).natAbs ≤ q := by
  have he : m*x.val/q = m*y.val/q := congrArg Fin.val h
  have hx : m*x.val < (m*x.val/q+1)*q :=
    (Nat.div_lt_iff_lt_mul (NeZero.pos q)).mp (Nat.lt_succ_self _)
  rw [he,add_mul,one_mul] at hx
  have hy := Nat.div_mul_le_self (m*y.val) q
  have ht : (mag (x-y)).natAbs ≤ x.val-y.val := by
    simpa only [Nat.cast_sub hle,ZMod.natCast_zmod_val] using
      centeredRepr_natCast_natAbs_le (q := q) (x.val-y.val)
  refine (Nat.mul_le_mul_left m ht).trans ?_
  rw [Nat.mul_sub]
  omega

theorem close {m : ℕ} (hm : 0 < m) (x y : Q) (h : bin hm x = bin hm y) :
    m*(mag (x-y)).natAbs ≤ q := by
  rcases le_total y.val x.val with hle|hle
  · exact close_of_le hm x y h hle
  have hz := centeredRepr_natCast_natAbs_le (q := q) 0
  rw [Nat.cast_zero] at hz
  have ht := centeredRepr_sub_natAbs_le (0:Q) (y-x)
  rw [zero_sub,neg_sub] at ht
  exact (Nat.mul_le_mul_left m (by omega : (mag (x-y)).natAbs ≤ (mag (y-x)).natAbs)).trans
    (close_of_le hm y x h.symm hle)

end

/-! ## Smooth measurements chosen after seeing the full mask -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "offer" => ViewObserver k
local notation "Adv" i:arg D:arg => advantage (native i) (dimension i) (publicSamples i) (fresh i) D

local notation "Meters" n:arg => Fin n → (Fin (count k) → R) →+ R

/-- Compare only responses related by linked high off-diagonal shifts. -/
def Smooth (d : offer) (n L : ℕ) :=
  ∀ A, ∃ f : Meters n, ∀ y w v, ∀ m : ℕ, 0 < m →
    (∀ i, m * (mag (f i (y+embed k w) - f i (y+embed k v))).natAbs ≤ modulus k) →
    |rate k d A (y+embed k w) - rate k d A (y+embed k v)| ≤ (L:ℝ)/m

theorem cover (d : offer) (n L m : ℕ) (hm : 0 < m) (hs : Smooth k d n L)
    {δ : ℝ} (hd : (L:ℝ)/m ≤ δ) :
    Cover k d (m^n) δ := by
  apply QuadraticCover.fixed
  intro A
  obtain ⟨f,hf⟩ := hs A
  refine ⟨Fin n → Fin m,inferInstance,by simp,
    fun w i ↦ bin hm (f i (embed k w)),fun w v he y ↦ ?_⟩
  refine (hf y w v m hm (fun i ↦ ?_)).trans hd
  rw [map_add,map_add,add_sub_add_left_eq_sub]
  exact close hm _ _ (congrFun he i)

noncomputable def grid (L : Polynomial ℕ) (a : ℕ) : Polynomial ℕ :=
  (L+1)*(Polynomial.X+1)^(a+1)

theorem grid_eval (L : Polynomial ℕ) (a : ℕ) :
    0 < (grid L a).eval k ∧ ((L.eval k:ℕ):ℝ)/((grid L a).eval k:ℕ) ≤ error a k := by
  simp only [grid,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,QuadraticKernel.error]
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem compact (n : ℕ) (L : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (h : ∀ᶠ i in atTop, Smooth i (d i) n (L.eval i)) : Compact d := by
  intro a
  refine ⟨(grid L a)^n,?_⟩
  filter_upwards [h] with i hi
  rw [Polynomial.eval_pow]
  exact cover i (d i) n (L.eval i) _ (grid_eval i L a).1 hi (grid_eval i L a).2

theorem original (hl : Hard dimension) (P : Polynomial ℕ) (d : ∀ i, ViewObserver i)
    (hd : Small d P) (n : ℕ) (L : Polynomial ℕ)
    (hr : ∀ᶠ i in atTop, Smooth i (d i) n (L.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (d i))) :=
  QuadraticCover.original hl P d hd (compact n L d hr)

end

end FormalProof4FHE.LWE.GSWOneCircular.QuadraticMeasurements

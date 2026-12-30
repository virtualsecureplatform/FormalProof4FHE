import FormalProof4FHE.LWE.GSWOneCircularAverageRefreshSecurity

/-! # Fresh bit errors at variable interval radii -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BitContraction
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise radiusAt)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open NativeTriangle (place)
open RecycleVariance (error)
open FreeSet (aux)

open SeedEnvelope (original)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open OnePairPhase (error)

open RefreshStep (Near value liftBit)

open SmudgedRow (exactRow errorRate)

/-! ## Density bound for an arbitrary smaller interval -/

section
variable {A C : Type} [Fintype A] [Fintype C] [Nonempty A] [Nonempty C]

theorem compare {m : ℕ} (h : Fintype.card C ≤ m * Fintype.card A) (e : A → C)
    (he : Function.Injective e) (f : C → ℝ) (hf : ∀ y, 0 ≤ f y) :
    (𝔼 x, f (e x)) ≤ (m:ℝ) * (𝔼 y, f y) := by
  classical
  have hl : ∑ x, f (e x) ≤ ∑ y, f y := by
    rw [← Finset.sum_image (f := f) (s := Finset.univ) he.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ hf y)
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _)).trans ?_
  rw [mul_assoc,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Finset.sum_nonneg fun y _ ↦ hf y)

end

/-! ## Uniform fresh bits at a variable noise radius -/

section

abbrev Coin (m : ℕ) := Fin (2*m+1)

def place (r m : ℕ) (z : ℤ) (h : z.natAbs+m ≤ r) (u : Coin m) : Coin r :=
  ⟨(z + u.val - m + r).toNat,by have := u.isLt; omega⟩

theorem place_eq {r m : ℕ} {z : ℤ} (h : z.natAbs+m ≤ r) (u : Coin m) :
    ((place r m z h u).val:ℤ) - r = z + (u.val - (m:ℤ)) := by
  unfold place
  simp only
  omega

theorem place_injective {r m : ℕ} {z : ℤ} (h : z.natAbs+m ≤ r) :
    Function.Injective (place r m z h) := by
  intro u v e
  have hu := place_eq h u
  rw [e,place_eq] at hu
  exact Fin.ext (by omega)

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "E₀" => WideCenter.radius k
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "UnitOp" => ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))) → ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k)))

abbrev Draw (r : ℕ) := (A₀) × Bool × Coin r

def offsetAt (r : ℕ) (u : Coin r) : R := (u.val:R) - ↑r
def dither (r : ℕ) (u : Coin r) : Row := (0,offsetAt k r u)

def sample (r : ℕ) (s : Ks) (v : Draw k r) : Row :=
  (v.1,binaryEmbed s ⬝ᵥ v.1 + liftBit p v.2.1 + offsetAt k r v.2.2)

noncomputable def missAt (e : ℕ) (s : Ks) (x : Bool) (Y : Row) : ℝ :=
  if Near s Y (liftBit p x) e then 0 else 1

theorem span_miss (e : ℕ) (s : Ks) (x : Bool) (Y : Row) :
    0 ≤ missAt k e s x Y ∧ missAt k e s x Y ≤ 1 := by
  unfold missAt
  split <;> norm_num

noncomputable def errorAt (r e : ℕ) (s : Ks) (G : UnitOp) :=
  𝔼 v : Draw k r, missAt k e s v.2.1 (G (sample k r s v))

theorem original (s : Ks) (G : UnitOp) :
    errorAt k (SmudgedRow.tolerance k) E₀ s G = errorRate k s G := rfl

theorem shifted {r m : ℕ} {y : R} (h : (LatticeCrypto.centeredRepr y).natAbs+m ≤ r)
    (u : Coin m) :
    offsetAt k r (place r m _ h u) = y + offsetAt k m u := by
  have ht := congrArg (fun z : ℤ ↦ (z:R)) (place_eq h u)
  simpa only [offsetAt,Int.cast_sub,Int.cast_add,Int.cast_natCast,
    ← LatticeCrypto.centeredRepr_intCast] using ht

end

end

/-! ## Embedding a random displacement into the fresh bit law -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

def embed (r m : ℕ) (s : Ks) (x : Bool) (Y : Row)
    (h : (LatticeCrypto.centeredRepr (value s Y - liftBit p x)).natAbs+m ≤ r)
    (v : (A₀) × Coin m) : Draw k r :=
  (Y.1 + v.1,x,place r m _ h v.2)

theorem injective {r m : ℕ} (s : Ks) (x : Bool) (Y : Row)
    (h : (LatticeCrypto.centeredRepr (value s Y - liftBit p x)).natAbs+m ≤ r) :
    Function.Injective (embed k r m s x Y h) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  have ha : a = b := add_left_cancel (congrArg Prod.fst he)
  exact Prod.ext ha (place_injective h (congrArg (fun z ↦ z.2.2) he))

theorem embedded {r m : ℕ} (s : Ks) (x : Bool) (Y : Row)
    (h : (LatticeCrypto.centeredRepr (value s Y - liftBit p x)).natAbs+m ≤ r)
    (v : (A₀) × Coin m) :
    sample k r s (embed k r m s x Y h v) = Y + exactRow k s v.1 + dither k m v.2 := by
  apply Prod.ext
  · simp [sample,embed,exactRow,dither]
  simp only [sample,embed,dotProduct_add,exactRow,dither,Prod.snd_add]
  rw [shifted k h,value]
  abel

theorem ratio {r m : ℕ} (h : r ≤ 12*m) :
    Fintype.card (Draw k r) ≤ 24 * Fintype.card ((A₀) × Coin m) := by
  simp only [Draw,Coin,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
  rw [mul_left_comm 24]
  exact Nat.mul_le_mul_left _ (by omega)

end

/-! ## One random recentering adds a bounded multiple of the average error -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "Ks" => Bits (aux k)
local notation "p" => modulus (FreeSet.index k)
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))
local notation "UnitOp" => ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))) → ((Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k)))

theorem mean {r m : ℕ} (h : r ≤ 12*m) (e : ℕ) (s : Ks) (x : Bool) (Y : Row)
    (hy : (LatticeCrypto.centeredRepr (value s Y - liftBit p x)).natAbs+m ≤ r)
    (G : UnitOp) :
    (𝔼 a : A₀, 𝔼 u : Coin m, missAt k e s x (G (Y + exactRow k s a + dither k m u))) ≤
      24 * errorAt k r e s G := by
  have hh := compare (ratio k h) _ (injective k s x Y hy)
    (fun v ↦ missAt k e s v.2.1 (G (sample k r s v))) (fun _ ↦ (span_miss k _ _ _ _).1)
  simpa only [NativePad.avg_prod,embedded,errorAt,Nat.cast_ofNat] using! hh

theorem nonneg (r e : ℕ) (s : Ks) (G : UnitOp) : 0 ≤ errorAt k r e s G :=
  Finset.expect_nonneg fun _ _ ↦ (span_miss k _ _ _ _).1

theorem one {r m b : ℕ} (h : r ≤ 12*m) (hb : b+B+m ≤ r) (e : ℕ)
    (s : Ks) (x : Bool) (Y V : Row) (hv : Near s V 0 B) (G : UnitOp) :
    (𝔼 a : A₀, 𝔼 u : Coin m,
      missAt k e s x (G (Y + (V + exactRow k s a) + dither k m u))) ≤
      missAt k b s x Y + 24 * errorAt k r e s G := by
  by_cases hy : Near s Y (liftBit p x) b
  · have he : (LatticeCrypto.centeredRepr (value s (Y + V) - liftBit p x)).natAbs+m ≤ r := by
      rw [Near,sub_zero] at hv
      rw [SmudgedRow.add_value,add_sub_right_comm]
      exact (Nat.add_le_add_right ((centeredRepr_add_natAbs_le _ _).trans
        (Nat.add_le_add hy hv)) m).trans hb
    have ht := mean k h e s x (Y+V) he G
    simpa only [add_assoc,missAt,hy,↓reduceIte,zero_add] using ht
  refine le_trans ?_ (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (nonneg k r e s G)))
  conv_rhs => rw [missAt,ite_eq_right hy]
  exact Finset.expect_le Finset.univ_nonempty fun a _ ↦
    Finset.expect_le Finset.univ_nonempty fun u _ ↦ (span_miss k _ _ _ _).2

end

end FormalProof4FHE.LWE.GSWOneCircular.BitContraction

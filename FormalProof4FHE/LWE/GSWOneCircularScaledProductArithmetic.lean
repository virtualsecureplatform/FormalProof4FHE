import FormalProof4FHE.LWE.GSWOneCircularPhaseContinuitySecurity
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverAccept
import FormalProof4FHE.LWE.GSWOneCircularWordPackingTranscript

/-! # The high word of a product of two ordinary LWE samples -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)

open VectorOnly (useRange)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWQuadraticPreimageGSW
open PhaseContinuity (Near stable)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Correction (multiply mulCost)
open IntervalCover.Circuit.Gates.Accept (widen extendCost)

/-! ## Decomposing a lifted binary LWE sample into two words -/

section

variable {p d E : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Q" => ZMod (p^2)
local notation "up" x:arg => (Nat.cast (ZMod.val x) : ZMod (p^2))
local notation "top" => WordPacking.digit p 1
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)
local notation "pr" => ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero 1)) (ZMod p)
local notation "v" => Fin d → ZMod p
local notation "wide" x:arg => (Int.cast (LatticeCrypto.centeredRepr x) : ZMod (p^2))
local notation "δ" => (dvd_refl (p^2) : p^(1+1) ∣ p^2)

/-- Multiply canonical representatives and retain the upper word. -/
def high (x y : P) : P := top (up x * up y)

theorem high_val (x y : P) : high x y = ((x.val * y.val / p : ℕ) : P) := by
  rw [high,← Nat.cast_mul,WordPacking.natCast δ,pow_one]

theorem split_word (y : Q) : y = up (pr y) + p * up (top y) := by
  have low : (pr y).val = y.val % p := by
    have hh := congrArg (pr) (ZMod.natCast_zmod_val y)
    rw [map_natCast] at hh
    rw [← hh,ZMod.val_natCast]
  have upper : (top y).val = y.val / p := by
    rw [WordPacking.digit,pow_one,ZMod.val_natCast,Nat.mod_eq_of_lt]
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos _)]
    simpa only [sq] using y.val_lt
  rw [low,upper,← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem upper_zero (x : P) : top (up x) = 0 := by
  rw [WordPacking.natCast δ,pow_one,Nat.div_eq_of_lt x.val_lt,Nat.cast_zero]

theorem high_multiple (x : Q) : top ((p : Q) * x) = pr x := by
  have ht := WordPacking.natCast δ (p*x.val)
  rw [pow_one,Nat.mul_div_cancel_left _ (NeZero.pos p),Nat.cast_mul,
    ZMod.natCast_zmod_val] at ht
  rw [ht]
  exact (map_natCast (pr) x.val).symm.trans (congrArg (pr) (ZMod.natCast_zmod_val _))

theorem lift_column (s : Bits d) (a : v) (f y : P) (hf : mag f ≤ E)
    (hy : y = (∑ i, binaryEmbed s i * a i) + f) :
    ∃ k : Q, mag (pr k) ≤ d + E + 2 ∧
      up y - (∑ i, binaryEmbed s i * up (a i)) = wide f - p * k := by
  let t : Q := (∑ i, binaryEmbed s i * up (a i)) + wide f
  have hl : pr t = y := by
    have he (i : Fin d) : pr (binaryEmbed s i * up (a i)) = binaryEmbed s i * a i := by
      cases hi : s i <;> simp [binaryEmbed,hi]
    rw [hy]
    simp only [t,map_add,map_sum,he,map_intCast,← LatticeCrypto.centeredRepr_intCast]
  have hh := (centeredRepr_intCast_natAbs_le (q := p^2) _).trans hf
  obtain ⟨b,hb,hb'⟩ := WordPacking.column δ s (fun i ↦ up (a i)) (wide f) 0 hh
  simp only [upper_zero,WordPacking.zero,add_zero,mul_zero,Finset.sum_const_zero,zero_add] at hb'
  refine ⟨up (top t),?_,?_⟩
  · rw [map_natCast,ZMod.natCast_zmod_val,show top t = b from hb']
    exact hb
  have h := split_word t
  rw [hl] at h
  rw [show up y = t - p * up (top t) from eq_sub_of_add_eq h.symm]
  unfold t
  abel

theorem lift_product {f g : P} {k l : Q} (hf : mag f ≤ E) (hg : mag g ≤ E)
    (hk : mag (pr k) ≤ d + E + 2) (hl : mag (pr l) ≤ d + E + 2) :
    mag (top ((wide f - (p:Q)*k) * (wide g - (p:Q)*l))) ≤
      E*E + 2 + (d+E+2)*E + E*(d+E+2) := by
  let t : Q := (p:Q)*k*l - k*wide g - wide f*l
  have ht : (wide f - (p:Q)*k) * (wide g - (p:Q)*l) = wide f * wide g + (p:Q)*t := by
    unfold t
    ring
  have hw : mag (pr t) ≤ (d+E+2)*E + E*(d+E+2) := by
    simp only [t,map_sub,map_mul,map_natCast,map_intCast,← LatticeCrypto.centeredRepr_intCast,
      ZMod.natCast_self,zero_mul]
    refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ?_
      ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul hf hl)))
    have h₀ : mag (0 : P) ≤ 0 := by simpa using centeredRepr_natCast_natAbs_le (q := p) 0
    refine (centeredRepr_sub_natAbs_le _ _).trans ?_
    simpa only [zero_add] using Nat.add_le_add h₀
      ((centeredRepr_mul_natAbs_le _ _).trans (Nat.mul_le_mul hk hg))
  obtain ⟨b,hb,hb'⟩ := WordPacking.plus δ (wide f * wide g) ((p:Q)*t)
  have hu := (WordPacking.small δ (wide f * wide g)).trans (Nat.succ_le_succ
    ((centeredRepr_mul_natAbs_le _ _).trans
      (Nat.mul_le_mul ((centeredRepr_intCast_natAbs_le _).trans hf)
        ((centeredRepr_intCast_natAbs_le _).trans hg))))
  rw [ht,hb',high_multiple]
  refine (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add hu hw))
    ((centeredRepr_natCast_natAbs_le _).trans hb)).trans ?_)
  omega

end

/-! ## Transferring a product bound to the public high words -/

section

variable {p d E : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Q" => ZMod (p^2)
local notation "up" x:arg => (Nat.cast (ZMod.val x) : ZMod (p^2))
local notation "top" => WordPacking.digit p 1
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)
local notation "v" => Fin d → ZMod p
local notation "V" => Fin d → ZMod (p^2)
local notation "wide" x:arg => (Int.cast (LatticeCrypto.centeredRepr x) : ZMod (p^2))
local notation "δ" => (dvd_refl (p^2) : p^(1+1) ∣ p^2)

local notation "S" => Bits d
local notation "dot" s:arg a:arg => dotProduct (binaryEmbed s) a

def diff {R : Type} [Ring R] (s : S) (y : R) (a : Fin d → R) : R :=
  y - dot s a

theorem carry (s : S) (y : Q) (a : V) :
    ∃ t : P, mag t ≤ d ∧ diff s (top y) (fun i ↦ top (a i)) = top (diff s y a) + t := by
  obtain ⟨c,hc,hc'⟩ := WordPacking.many δ (fun i ↦ binaryEmbed s i * a i)
    (diff s y a) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hc
  have ht : (∑ i, binaryEmbed s i * a i) + diff s y a = y := by
    unfold diff dotProduct
    abel
  have he (i : Fin d) : top (binaryEmbed s i * a i) = binaryEmbed s i * top (a i) := by
    cases hi : s i <;> simp [binaryEmbed,hi,WordPacking.zero]
  rw [ht] at hc'
  simp only [he] at hc'
  refine ⟨c,(centeredRepr_natCast_natAbs_le _).trans hc,?_⟩
  rw [diff,dotProduct]
  rw [hc']
  abel

theorem double_carry (s : S) (y z : Q) (a b : V) :
    ∃ t : P, mag t ≤ d+d*d+d ∧
      diff s (diff s (top (y*z)) (fun i ↦ top (a i*z)))
        (fun j ↦ diff s (top (y*b j)) (fun i ↦ top (a i*b j))) =
          top (diff s y a * diff s z b) + t := by
  have right (x : Q) : ∃ t : P, mag t ≤ d ∧
      diff s (top (y*x)) (fun i ↦ top (a i*x)) = top (diff s y a*x) + t := by
    have he : diff s (y*x) (fun i ↦ a i*x) = diff s y a*x := by
      simp only [diff,dotProduct,sub_mul,Finset.sum_mul,mul_assoc]
    rw [← he]
    exact carry _ _ _
  obtain ⟨u,hu,hu'⟩ := right z
  choose f hf hf' using fun j ↦ right (b j)
  obtain ⟨l,hl,hl'⟩ := carry s (diff s y a*z) (fun j ↦ diff s y a*b j)
  have hm : diff s (diff s y a*z) (fun j ↦ diff s y a*b j) = diff s y a * diff s z b := by
    simp only [diff,dotProduct,mul_sub,Finset.mul_sum,mul_left_comm]
  rw [hm] at hl'
  have hh : mag (dot s f) ≤ d*d := by
    simpa only [vecMul,of_apply] using HelperEntropy.inner_bound s
      (of fun i (_ : Fin 1) ↦ f i) d (fun i _ ↦ hf i) 0
  refine ⟨u - dot s f + l, (centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add hu hh)) hl),?_⟩
  simp only [hu',hf']
  rw [add_left_comm,← hl']
  simp only [diff,dotProduct,mul_add,Finset.sum_add_distrib]
  abel

/-- The quadratic form computed solely from the two masks. -/
def form (s : S) (a b : v) : P :=
  dot s (fun j ↦ dot s (fun i ↦ high (a i) (b j)))

/-- The new mask uses the two cross terms. -/
def cross (a b : v) (y z : P) (i : Fin d) : P :=
  high (a i) z + high y (b i)

theorem product (s : S) (a b : v) (y z f g : P)
    (hy : y = dot s a + f) (hz : z = dot s b + g)
    (hf : mag f ≤ E) (hg : mag g ≤ E) :
    mag (diff s (high y z) (cross a b y z) + form s a b) ≤ (d+2*E+2)^2 := by
  obtain ⟨k,hk,hk'⟩ := lift_column s a f y hf hy
  obtain ⟨l,hl,hl'⟩ := lift_column s b g z hg hz
  obtain ⟨t,ht,ht'⟩ := double_carry s (up y) (up z) (fun i ↦ up (a i)) (fun j ↦ up (b j))
  have ha : diff s (high y z) (cross a b y z) + form s a b =
      top ((wide f - (p:Q)*k) * (wide g - (p:Q)*l)) + t := by
    simp only [diff,dotProduct] at ht'
    rw [← hk',← hl',← ht']
    simp only [diff,cross,form,high,dotProduct,mul_add,mul_sub,Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    abel
  rw [ha]
  refine (centeredRepr_add_natAbs_le _ _).trans
    ((Nat.add_le_add (lift_product hf hg hk hl) ht).trans ?_)
  nlinarith

end

end FormalProof4FHE.LWE.GSWOneCircular.ScaledProduct

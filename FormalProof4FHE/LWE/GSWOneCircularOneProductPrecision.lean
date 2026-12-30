import FormalProof4FHE.LWE.GSWOneCircularOneProductLayout

/-! # Exact strict projections within the compiler error allowance -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OneProduct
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

open NativeResize (ready)
open FreeSet (aux rounds)

open SeedEnvelope (original)

open TriangleShuffle (masks)
open FirstMask (draw)

open RadixDrift (assemble)
open WordPacking (digit)

/-! ## Digit errors for a packed interval correction -/

section

open RadixDrift (collect offset coins)

variable {p q L r : ℕ} [NeZero p] [NeZero q]
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

omit [NeZero p] [NeZero q] in
theorem unsigned (hr : 2*r < p) (x : ZMod q) (hx : mag x ≤ r) :
    ∃ y : ZMod p, y.val ≤ 2*r ∧ (y.val : ZMod q) = (r : ZMod q) + x := by
  let a := (r:ℤ) + LatticeCrypto.centeredRepr x
  have ha : 0 ≤ a := by dsimp [a]; omega
  have hb : a.toNat ≤ 2*r := by dsimp [a]; omega
  refine ⟨↑a.toNat,?_⟩
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt (hb.trans_lt hr)]
  refine ⟨hb,?_⟩
  rw [← Int.cast_natCast,Int.toNat_of_nonneg ha]
  simp only [a,Int.cast_add,Int.cast_natCast,← LatticeCrypto.centeredRepr_intCast]

theorem bounded (hq : q = p^L) (hr : 2*r < p) {t : ℕ} {f : Fin L → ZMod q}
    (hf : f ∈ support (coins q L r t)) (j : Fin L) :
    (digit p j.val (collect p (offset q L r + f))).val ≤ 2*r := by
  have ha (i : Fin L) : mag (f i) ≤ r :=
    UniformInterval.sample_support_centered_bound _ _ _ _
      (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ f hf i)
  choose y hy he using fun i ↦ unsigned hr (f i) (ha i)
  have hz : collect p (offset q L r + f) = assemble q y := by
    rw [RadixDrift.assemble_eq]
    exact congrArg (collect p) (funext fun i ↦ (he i).symm)
  rw [hz,assemble,WordPacking.unpack hq.symm.dvd]
  exact hy j

end
section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "b" => width (FreeSet.index k) - width (FreeSet.index k) / 3
local notation "Ks" => Bits (aux k)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "d" => aux k
local notation "p" => modulus (FreeSet.index k)
local notation "L" => ((aux k)*(aux k))
local notation "Q" => (modulus (FreeSet.index k))^(aux k * aux k)
local notation "S" => WideCenter.radius k
local notation "D" => WideCenter.room k
local notation "R" => WideCenter.depth k
local notation "V" => Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Letters" => Fin ((aux k)*(aux k)) → ZMod
  ((modulus (FreeSet.index k))^(aux k * aux k))
local notation "Row" => (Fin (aux k) → ZMod ((modulus (FreeSet.index k))^(aux k * aux k))) ×
  ZMod ((modulus (FreeSet.index k))^(aux k * aux k))

def output (s : Ks) (x : V) (f : Letters) : Row :=
  (x,RadixDrift.sum s x (product k s) +
    RadixDrift.collect p (RadixDrift.offset Q L S + f))

theorem response (hr : 2*S < p) (s : Ks) (x : V) {f : Letters}
    (hf : f ∈ support (RadixDrift.coins Q L S R)) (c : Col) :
    ∃ y : ZMod p, (LatticeCrypto.centeredRepr y).natAbs ≤ d + 2*S + 1 ∧
      (extract k (output k s x f)).2 c =
        (binaryEmbed s ᵥ* masksOf k x) c + (y + Triangle.signal b s c) := by
  let j := (layout k c).2
  let E₀ := RadixDrift.collect p (RadixDrift.offset Q L S + f)
  obtain ⟨m,hm,he⟩ := RadixDrift.coordinate (show Q = p^L from rfl) s x (product k s) j
  obtain ⟨v₀,hv,hh⟩ := WordPacking.plus (pow_dvd_pow p j.isLt) (RadixDrift.sum s x (product k s)) E₀
  have hsig : RadixDrift.unpack p L (product k s) j = Triangle.signal b s c := lookup k s c
  rw [hsig] at he
  change digit p j.val (RadixDrift.sum s x (product k s)) =
    (binaryEmbed s ᵥ* masksOf k x) c + Triangle.signal b s c + (m : ZMod p) at he
  refine ⟨digit p j.val E₀ + ((m+v₀:ℕ) : ZMod p),?_,?_⟩
  · refine (centeredRepr_add_natAbs_le _ _).trans ((Nat.add_le_add («b» := 2*S) ?_
      (centeredRepr_natCast_natAbs_le _)).trans ?_)
    · have hDigit := bounded (show Q = p^L from rfl) hr hf j
      exact (show (LatticeCrypto.centeredRepr (digit p j.val E₀)).natAbs ≤
        (digit p j.val E₀).val by simpa using
          centeredRepr_natCast_natAbs_le (q := p) (digit p j.val E₀).val).trans hDigit
    omega
  rw [body_apply]
  change digit p j.val (RadixDrift.sum s x (product k s) + E₀) = _
  rw [hh,he,Nat.cast_add]
  abel

theorem valid (hr : 2*S < p) (hd : d + 2*S + 1 ≤ D)
    (s : Ks) (x : V) {f : Letters} (hf : f ∈ support (RadixDrift.coins Q L S R)) :
    ∃ u : Ys, (∀ c, (LatticeCrypto.centeredRepr (u c)).natAbs ≤ D) ∧
      extract k (output k s x f) = draw s (u + Triangle.signal b s) (masksOf k x) := by
  choose u hu he using response k hr s x hf
  exact ⟨u,fun c ↦ (hu c).trans hd,Prod.ext rfl (funext he)⟩

end

/-! ## Room for every carry and the independent digit noise -/

section

open IntervalCover (noise radiusAt)
open FreeSet (aux)

variable (k : ℕ)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "d" => aux k
local notation "w" => width (FreeSet.index k)
local notation "R₀" => rounds k
local notation "fee" => (count k : ℝ) * (1/2:ℝ)^(width (FreeSet.index k))
local notation "p" => modulus (FreeSet.index k)
local notation "S" => WideCenter.radius k
local notation "D" => WideCenter.room k

def Room := 2*S < p ∧ d + 2*S + 1 ≤ D ∧ 3 ≤ R₀

theorem holds (hk : 1 ≤ k) (hr : 18*6 ≤ R₀) : Room k := by
  have hS : (k+1)^6 ≤ S := WideCenter.power k 6 hk hr
  have hl : 4 ≤ S := by
    exact le_trans (by decide : 4 ≤ 2^6) ((Nat.pow_le_pow_left (by omega) _).trans hS)
  have hh : d ≤ S := by
    refine (IntervalTriangle.room k).trans (le_trans ?_ hS)
    rw [← Tangent.Clique.Direct.Flip.Original.size_eq]
    simp only [Tangent.Clique.Direct.Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_ofNat,
      Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    rw [pow_succ,mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨?_,?_,by omega⟩
  · have hw : 2 ≤ w := by
      change 4 ≤ 2^(w/3/3) at hl
      by_contra! hn
      rw [show w/3/3 = 0 by omega] at hl
      omega
    rw [show p = 2^w by unfold modulus; rfl]
    unfold WideCenter.radius
    rw [← pow_succ']
    exact Nat.pow_lt_pow_right (by decide) (by omega)
  change d + 2*S + 1 ≤ S^2
  nlinarith

theorem ready : ∀ᶠ i in atTop, Room i := by
  filter_upwards [eventually_ge_atTop 1,FreeSet.growing.eventually (eventually_ge_atTop (18*6))]
    with i hi hr
  exact holds i hi hr

theorem masks (hr : 3 ≤ R₀) : (𝔼 A : As, original k A) ≤ fee := by
  have hs : Fintype.card Unit ≤ 2^SeedMenu.bits k := by
    simp only [Fintype.card_unit]
    exact Nat.succ_le_of_lt (by positivity)
  exact RecycleVariance.moved _ (fun _ : Unit ↦ Equiv.refl As) (fun _ ↦ ())
    (SeedEnvelope.original_cost k) (SeedMenu.mask_space k hr hs)

end

end FormalProof4FHE.LWE.GSWOneCircular.OneProduct

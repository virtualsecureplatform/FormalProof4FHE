import FormalProof4FHE.LWE.GSWOneCircularBitScaleSecurity

/-! # Modular halving and repeated carry correction -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RefreshStep
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open SeedEnvelope (original)

open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open BinaryGate (phase)
open NativeHalf (half top_or_zero)

/-! ## Halving a modular phase up to one binary carry -/

section
variable {q : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

def liftBit (q : ℕ) (u : Bool) : ZMod q := if u then ↑(q/2) else 0

theorem even (hq : q = 2 * (q/2)) (x : R) :
    2 ∣ LatticeCrypto.centeredRepr (2*x) := by
  let z := LatticeCrypto.centeredRepr (2*x)
  have he : ((2 * (x.val : ℤ) : ℤ) : R) = (z : R) := by
    rw [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,ZMod.natCast_zmod_val]
    exact LatticeCrypto.centeredRepr_intCast _
  have ht := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hd : (2:ℤ) ∣ q := by exact_mod_cast (show 2 ∣ q from ⟨_,hq⟩)
  exact (dvd_sub_left (dvd_mul_right 2 (x.val : ℤ))).mp (hd.trans ht)

/-- Doubling forgets exactly a possible half-modulus carry. -/
theorem carry (hq : q = 2 * (q/2)) (x : R) :
    ∃ u, 2 * mag (x - liftBit q u) ≤ mag (2*x) := by
  obtain ⟨z,hz⟩ := even hq x
  have he : 2 * (x - (z:R)) = 0 := by
    have hh := LatticeCrypto.centeredRepr_intCast (2*x)
    rw [hz,Int.cast_mul,Int.cast_ofNat] at hh
    rw [mul_sub,hh,sub_self]
  obtain ⟨u,hu⟩ : ∃ u, x - (z:R) = liftBit q u := by
    rcases top_or_zero hq _ he with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  refine ⟨u,?_⟩
  rw [← hu,sub_sub_cancel,hz,Int.natAbs_mul]
  exact Nat.mul_le_mul_left _ (centeredRepr_intCast_natAbs_le z)

end

/-! ## Charging one dropped bit per mask entry and one for the response -/

section
variable {q d : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Row" => (Fin d → ZMod q) × ZMod q
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

def value (s : Bits d) (Y : Row) : R := Y.2 - binaryEmbed s ⬝ᵥ Y.1

def rounded (Y : Row) : Row := (fun i ↦ half (Y.1 i),half Y.2)

def dropped (s : Bits d) (Y : Row) : ℕ :=
  ∑ i, if s i then NativeHalf.low (Y.1 i) else 0

omit [NeZero q] in
theorem bound (s : Bits d) (Y : Row) : dropped s Y ≤ d := by
  unfold dropped
  refine (Finset.sum_le_card_nsmul _ _ 1 ?_).trans_eq (by simp)
  intro i _
  unfold NativeHalf.low
  split <;> omega

theorem dot (s : Bits d) (Y : Row) :
    binaryEmbed s ⬝ᵥ Y.1 = 2 * (binaryEmbed s ⬝ᵥ (rounded Y).1) + ↑(dropped s Y) := by
  simp only [dotProduct,dropped,Nat.cast_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases hi : s i <;> simp [binaryEmbed,hi,rounded]
  exact (NativeHalf.twice_half _).symm

theorem identity (s : Bits d) (Y : Row) (x : R) :
    2 * (value s (rounded Y) - x) = (value s Y - 2*x) +
      ↑(dropped s Y) - ↑(NativeHalf.low Y.2) := by
  rw [value,value,dot s Y]
  have hh : 2 * (rounded Y).2 + ↑(NativeHalf.low Y.2) = Y.2 := NativeHalf.twice_half Y.2
  linear_combination hh

theorem short (s : Bits d) (Y : Row) (x : R) :
    mag (2 * (value s (rounded Y) - x)) ≤ mag (value s Y - 2*x) + d + 1 := by
  rw [identity]
  refine (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add
    ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add le_rfl
      ((centeredRepr_natCast_natAbs_le _).trans (bound s Y)))) ?_)
  exact (centeredRepr_natCast_natAbs_le _).trans (by unfold NativeHalf.low; omega)

theorem halve (hq : q = 2 * (q/2)) (s : Bits d) (Y : Row) (x : R) :
    ∃ u, 2 * mag (value s (rounded Y) - x - liftBit q u) ≤ mag (value s Y - 2*x) + d + 1 := by
  obtain ⟨u,hu⟩ := carry hq (value s (rounded Y) - x)
  exact ⟨u,hu.trans (short _ _ _)⟩

end

/-! ## Removing the carry by a binary refresh at the same weight -/

section
variable {q d : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Row" => (Fin d → ZMod q) × ZMod q
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

def Near (s : Bits d) (Y : Row) (x : R) (E : ℕ) := mag (value s Y - x) ≤ E

/-- Refresh at the original weight. Each evaluation has one ciphertext input
and output and preserves the secret and modulus. -/
def Preserves (s : Bits d) (F : Row → Row) (h E e : ℕ) :=
  ∀ (Y : Row) (u : Bool), Near s Y (liftBit q u) (h+E) → Near s (F Y) (liftBit q u) e

def prepare (h : ℕ) (Y : Row) : Row := ((rounded Y).1,(rounded Y).2 - h)

def step (h : ℕ) (F : Row → Row) (Y : Row) : Row :=
  rounded Y - F (prepare h Y)

omit [NeZero q] in
theorem prepare_phase (h : ℕ) (Y : Row) (s : Bits d) :
    value s (prepare h Y) = value s (rounded Y) - h := by
  simp only [prepare,value]
  abel

omit [NeZero q] in
theorem sub (Y V : Row) (s : Bits d) :
    value s (Y - V) = value s Y - value s V := by
  simp only [value,Prod.fst_sub,Prod.snd_sub,dotProduct_sub]
  abel

theorem midpoint {h x : ℕ} (hx : x ≤ 2*h) :
    mag ((x:R)-(h:R)) ≤ h := by
  have hs : ((x:R)-(h:R)) = (((x:ℤ)-(h:ℤ) : ℤ) : R) := by push_cast; rfl
  rw [hs]
  exact (centeredRepr_intCast_natAbs_le _).trans (by omega)

theorem rounding (hq : q = 2 * (q/2)) (s : Bits d) (Y : Row) {h E x : ℕ}
    (hx : x ≤ 2*h) (hd : d+1 ≤ E) (hy : Near s Y (2*(x:R)) E) :
    ∃ u, Near s (prepare h Y) (liftBit q u) (h+E) ∧
      2 * mag (value s (rounded Y) - (x:R) - liftBit q u) ≤ E+d+1 := by
  obtain ⟨u,hu⟩ := halve hq s Y (x:R)
  have hh := hu.trans (Nat.add_le_add_right (Nat.add_le_add_right hy _) _)
  refine ⟨u,?_,hh⟩
  rw [Near,prepare_phase,show value s (rounded Y) - (h:R) - liftBit q u =
    ((x:R)-(h:R)) + (value s (rounded Y) - (x:R) - liftBit q u) by abel]
  exact (centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (midpoint hx) (by omega))

theorem correct (hq : q = 2 * (q/2)) {s : Bits d} {F : Row → Row} {h E e x : ℕ}
    (hf : Preserves s F h E e) (he : d+1+2*e ≤ E) (hx : x ≤ 2*h)
    {Y : Row} (hy : Near s Y (2*(x:R)) E) : Near s (step h F Y) x E := by
  obtain ⟨u,hz,hu⟩ := rounding hq s Y hx (by omega) hy
  have h₁ := hf _ u hz
  unfold Near at h₁
  rw [Near,step,sub,show value s (rounded Y) - value s (F (prepare h Y)) - (x:R) =
    (value s (rounded Y) - (x:R) - liftBit q u) - (value s (F (prepare h Y)) - liftBit q u) by abel]
  exact (centeredRepr_sub_natAbs_le _ _).trans (by omega)

end

/-! ## A uniform noise invariant for repeated halving -/

section
variable {q d : ℕ} [NeZero q]
local notation "Row" => (Fin d → ZMod q) × ZMod q

def run (h : ℕ) (F : ℕ → Row → Row) : ℕ → Row → Row
  | 0,Y => Y
  | r+1,Y => run h F r (step h (F r) Y)

theorem repeated (hq : q = 2 * (q/2)) {s : Bits d} {F : ℕ → Row → Row} {h E e x r : ℕ}
    (hf : ∀ u < r, Preserves s (F u) h E e) (he : d+1+2*e ≤ E) (hx : 2^r*x ≤ 4*h)
    {Y : Row} (hy : Near s Y ↑(2^r*x) E) : Near s (run h F r Y) x E := by
  induction r generalizing Y with
  | zero => simpa only [pow_zero,one_mul,run] using hy
  | succ r ih =>
    rw [pow_succ',mul_assoc] at hx hy
    rw [Nat.cast_mul,Nat.cast_ofNat] at hy
    exact ih (fun u hu ↦ hf u (Nat.lt_succ_of_lt hu)) (by omega)
      (correct hq (hf r (Nat.lt_succ_self _)) he (by omega) hy)

end

end FormalProof4FHE.LWE.GSWOneCircular.RefreshStep

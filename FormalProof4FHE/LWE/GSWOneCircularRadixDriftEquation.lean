import FormalProof4FHE.LWE.GSWOneCircularRadixDriftCarry

/-! # One packed inner product and the full digit equations -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RadixDrift
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Worst.Padding
open FormalProof4FHE.BlockBinary

open RecycleVariance (error)

open WordPacking (digit)
open LatticeCrypto (centeredRepr)

section

variable {p q L d : ℕ} [NeZero p] [NeZero q]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "mag" x:arg => Int.natAbs (centeredRepr x)
local notation "Words" => Fin L → ZMod p
local notation "Tall" => Fin L → ZMod q
local notation "Ks" => Bits d
local notation "As" => Matrix (Fin d) (Fin L) (ZMod p)
local notation "Tr" => BatchTranscript (ZMod p) d L
local notation "V" => Fin d → ZMod q

def vector (q : ℕ) (A : As) : Fin d → ZMod q := fun i ↦ assemble q (A i)

def read (p L : ℕ) (a : V) : Matrix (Fin d) (Fin L) (ZMod p) :=
  Matrix.of fun i ↦ unpack p L (a i)

omit [NeZero q] in
theorem read_vector (hq : q = p^L) (A : As) : read p L (vector q A) = A := by
  ext i j
  exact congrFun (digit_eq hq (A i)) j

def sum (s : Ks) (a : V) (z : Q) : Q := binaryEmbed s ⬝ᵥ a + z

theorem coordinate (hq : q = p^L) (s : Ks) (a : V) (z : Q) (j : Fin L) :
    ∃ c : ℕ, c ≤ d ∧ unpack p L (sum s a z) j =
      (binaryEmbed s ᵥ* read p L a) j + unpack p L z j + c := by
  have h : p^(j.val+1) ∣ q := (pow_dvd_pow p j.isLt).trans hq.symm.dvd
  obtain ⟨c,hc,he⟩ := WordPacking.many h (fun i ↦ binaryEmbed s i * a i) z Finset.univ
  have hi (i : Fin d) : digit p j.val (binaryEmbed s i * a i) =
      binaryEmbed s i * digit p j.val (a i) := by
    cases hh : s i <;> simp [binaryEmbed,hh,WordPacking.zero]
  simp only [hi] at he
  exact ⟨c,by simpa using hc,he⟩

theorem error (hq : q = p^L) (s : Ks) (A : As) (z e : Words)
    {B : ℕ} (he : ∀ i, mag (e i) ≤ B) (j : Fin L) :
    mag (unpack p L (sum s (vector q A) (assemble q z)) j -
      (binaryEmbed s ᵥ* A + (e + z)) j) ≤ d+B := by
  obtain ⟨c,hc,hh⟩ := coordinate hq s (vector q A) (assemble q z) j
  rw [read_vector hq,digit_eq hq] at hh
  rw [hh,Pi.add_apply,Pi.add_apply]
  convert (centeredRepr_sub_natAbs_le (c : P) (e j)).trans
    (Nat.add_le_add ((centeredRepr_natCast_natAbs_le _).trans hc) (he j)) using 3
  abel

theorem carry (hq : q = p^L) (s : Ks) (A : As) (z e : Words)
    {B : ℕ} (he : ∀ i, mag (e i) ≤ B) :
    ∃ f : Tall, (∀ i, mag (f i) ≤ d+B+1) ∧
      sum s (vector q A) (assemble q z) =
        assemble q (binaryEmbed s ᵥ* A + (e + z)) + collect p f := by
  have hh := nearby hq _ _ (error hq s A z e he)
  rwa [inverse hq] at hh

theorem vector_read (hq : q = p^L) (a : V) : vector q (read p L a) = a :=
  funext fun i ↦ inverse hq (a i)

def uniformMasks (hq : q = p^L) : As ≃ V where
  toFun := vector q
  invFun := read p L
  left_inv := read_vector hq
  right_inv := vector_read hq

def pair (q : ℕ) (X : Tr) : (Fin d → ZMod q) × ZMod q :=
  (vector q X.1,assemble q X.2)

def joint (hq : q = p^L) : Tr ≃ (V) × Q where
  toFun := pair q
  invFun := fun x ↦ (read p L x.1,unpack p L x.2)
  left_inv X := Prod.ext (read_vector hq X.1) (digit_eq hq X.2)
  right_inv x := Prod.ext (vector_read hq x.1) (inverse hq x.2)

end

end FormalProof4FHE.LWE.GSWOneCircular.RadixDrift

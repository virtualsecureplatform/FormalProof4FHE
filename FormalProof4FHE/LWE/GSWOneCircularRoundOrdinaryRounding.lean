import FormalProof4FHE.LWE.GSWOneCircularRoundTriangleReduction

/-! # Coupling rounded binary equations to narrow LWE -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary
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

open Tangent.Clique.Direct.Flip.Original (size size_eq)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open NativeBias (uniform_average)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open RoundTriangle (Report truncate report)
open Sketch (accept)

/-! ## A public offset and one-sided rounding errors -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "Q" => ZMod q
local notation "P" => ZMod p
local notation "L" => ZMod l
local notation "mag" => LatticeCrypto.centeredRepr
local notation "high" => HelperEntropy.high

omit [NeZero q] in
theorem compensate (x : Q) (c : ℕ) (hx : (mag x).natAbs ≤ c) :
    ∃ m : ℕ, m ≤ 2*c ∧ x + c = m := by
  have hn : 0 ≤ mag x + c := by omega
  refine ⟨(mag x + c).toNat,by omega,?_⟩
  conv_rhs => rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Int.cast_add,Int.cast_natCast,
    ← LatticeCrypto.centeredRepr_intCast]

omit [NeZero q] in
theorem project (hq : q = l*p) (x : L) (a : P) :
    truncate l p ((x.val : Q) + ((l*a.val : ℕ) : Q)) = a := by
  have hh : x.val + l*a.val < q := by
    rw [hq]
    refine lt_of_lt_of_le ?_ (Nat.mul_le_mul_left l a.val_lt)
    rw [Nat.mul_succ]
    have := x.val_lt
    omega
  simp only [truncate,← Nat.cast_add,ZMod.val_natCast,Nat.mod_eq_of_lt hh]
  rw [Nat.add_mul_div_left _ _ (NeZero.pos l),Nat.div_eq_of_lt x.val_lt,zero_add,
    ZMod.natCast_zmod_val]

omit [NeZero q] in
theorem safe (hq : q = l*p) (hz : p = z*y) (D m : ℕ) (hm : m ≤ l*D)
    (a : P) (ha : a.val % z + D < z) :
    truncate (l*z) y (high hq a + (m:Q)) = truncate z y a := by
  have hd : a.val / z < y := by
    rw [Nat.div_lt_iff_lt_mul (NeZero.pos z),mul_comm,← hz]
    exact a.val_lt
  have hs : l*(a.val % z) + m < l*z :=
    (Nat.add_le_add_left hm _).trans_lt (by
      rw [← Nat.mul_add]
      exact Nat.mul_lt_mul_of_pos_left ha (NeZero.pos _))
  have he : l*a.val + m = (l*(a.val % z) + m) + l*z*(a.val/z) := by
    conv_lhs => rw [← Nat.mod_add_div a.val z]
    ring
  let c := ((l*(a.val % z) + m : ℕ) : ZMod (l*z))
  have hv : c.val = l*(a.val % z) + m := by
    simp only [c,ZMod.val_natCast,Nat.mod_eq_of_lt hs]
  let b := truncate z y a
  have hb : b.val = a.val / z := by simp only [b,truncate,ZMod.val_natCast,Nat.mod_eq_of_lt hd]
  change truncate (l*z) y (((l*a.val : ℕ) : Q) + (m:Q)) = b
  rw [← Nat.cast_add,he,← hv,← hb,Nat.cast_add]
  exact project (by rw [hq,hz,Nat.mul_assoc]) c b

end

/-! ## Simultaneous rounding of the high masks and the responses -/

section

variable {q p l z y d : ℕ} [NeZero q] [NeZero p] [NeZero l] [NeZero z] [NeZero y]
local notation "Q" => ZMod q
local notation "N" => Nat.choose d 2
local notation "C" => Fin (Nat.choose d 2)
local notation "A" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "U" => Recycle.Table (Recycle.Vec l d) (Nat.choose d 2)
local notation "Body" => Fin (Nat.choose d 2) → ZMod q
local notation "Tri" => BatchTranscript (ZMod q) d (Nat.choose d 2)
local notation "Ks" => Bits d
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "mag" => LatticeCrypto.centeredRepr
local notation "high" => HelperEntropy.high

def projected (l p : ℕ) (X : Matrix (Fin d) (Fin N) Q) :=
  of fun i j ↦ truncate l p (X i j)

def adjust (l p z y E : ℕ) (X : Tri) : Report p y d :=
  (projected l p X.1,fun i ↦ truncate (l*z) y (X.2 i + ((l*(d+E) : ℕ) : Q)))

def widthCost (d E : ℕ) := 2*(d+E)

omit [NeZero q] in
theorem masks (hq : q = l*p) (c : U) (M : A) :
    projected l p (rows (NativeTriangle.place q c M)) = rows M := by
  ext i j
  simp only [projected,NativeTriangle.place,Equiv.apply_symm_apply,of_apply]
  exact project hq (c j i) (M j i)

theorem low_error (E : ℕ) (s : Ks) (c : U) (f : Body)
    (hf : ∀ i, (mag (f i)).natAbs ≤ E) (i : C) :
    (mag (((binaryEmbed s) ᵥ* HelperEntropy.low q (rows c)) i + f i)).natAbs ≤ l*(d+E) := by
  rw [Nat.mul_add,Nat.mul_comm l d]
  refine (centeredRepr_add_natAbs_le _ _).trans
    (Nat.add_le_add (HelperEntropy.inner_bound s _ l ?_ i)
      ((hf i).trans (Nat.le_mul_of_pos_left _ (NeZero.pos _))))
  exact fun _ j ↦ (centeredRepr_natCast_natAbs_le _).trans (c j _).val_lt.le

theorem coupling (hq : q = l*p) (hz : p = z*y) (E t : ℕ) (s : Ks) (M : A) (c : U)
    (f : Body) (hf : ∀ i, (mag (f i)).natAbs ≤ E)
    (ha : ∀ i, (((bits s) ᵥ* rows M) i).val % z + widthCost d E < z) :
    adjust l p z y E (encode (binaryEmbed s) (NativeTriangle.place q c M) f) =
      report z y t s M false := by
  refine Prod.ext (masks hq c M) ?_
  funext i
  obtain ⟨m,hm,he⟩ := compensate _ _ (low_error E s c f hf i)
  have hm' : m ≤ l*widthCost d E := by rw [widthCost,mul_left_comm]; exact hm
  simp only [adjust,encode,Recycle.batch,NativeTriangle.place,Equiv.apply_symm_apply,
    HelperEntropy.body_join hq,report,Bool.false_eq_true,ite_false,add_zero,
    Pi.add_apply,Function.comp_apply]
  rw [add_assoc] at he
  rw [add_comm _ (high hq _),add_assoc,add_assoc,he]
  exact safe hq hz _ m hm' _ (ha i)

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundOrdinary

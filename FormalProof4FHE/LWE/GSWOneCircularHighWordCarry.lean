import FormalProof4FHE.LWE.GSWOneCircularProductBaselineSecurity

/-! # Absorbing the carry of a uniformly padded lower word -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HighWord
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

open TriangleCenter (yes)

open TriangleShuffle (masks)

open WordPacking (digit number)

open RadixDrift (assemble collect coins equation)

/-! ## Two radix words, with a uniform lower pad -/

section
variable {q d : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "D" => ZMod (q^2)

def lo (x : D) : Q := digit q 0 x
def hi (x : D) : Q := digit q 1 x
def join (x y : Q) : D := assemble (q^2) ![x,y]

theorem lo_join (x y : Q) : lo (join x y) = x :=
  WordPacking.unpack (dvd_refl (q^2)) ![x,y] 0 0

theorem hi_join (x y : Q) : hi (join x y) = y :=
  WordPacking.unpack (dvd_refl (q^2)) ![x,y] 0 1

theorem join_parts (z : D) : join (lo z) (hi z) = z := by
  have hh : ![lo z,hi z] = RadixDrift.unpack q 2 z := by
    funext i
    fin_cases i <;> rfl
  rw [join,hh,RadixDrift.inverse rfl]

omit [NeZero q] in
theorem join_eq (x y : Q) : join x y = (x.val : D) + (q:D)*y.val := by
  simp [join,assemble,number,Fin.sum_univ_two]

def elevate (y : Q) : D := (q:D)*y.val

omit [NeZero q] in
theorem multiple (x : ℕ) : (q:D)*(x:ℕ) = elevate (x:Q) := by
  rw [elevate,ZMod.val_natCast]
  conv_lhs => rhs; rw [← Nat.mod_add_div x q]
  have hz : (q:D)^2 = 0 := by rw [← Nat.cast_pow,ZMod.natCast_self]
  rw [Nat.cast_add,Nat.cast_mul,mul_add,← mul_assoc,← sq,hz,zero_mul,add_zero]

theorem elevate_add (x y : Q) : elevate (x+y) = elevate x + elevate y := by
  have h := multiple (q := q) (x.val+y.val)
  simpa only [Nat.cast_add,ZMod.natCast_zmod_val,mul_add] using! h.symm

theorem add_high (x y z : Q) : join x y + elevate z = join x (y+z) := by
  have hj (u : Q) : join x u = (x.val:D) + elevate u := join_eq x u
  rw [hj,hj,elevate_add,add_assoc]

theorem add_parts (x : D) (z : Q) : x + elevate z = join (lo x) (hi x+z) := by
  rw [← add_high,join_parts]

theorem join_lower (x y : Q) : join x y = join x 0 + elevate y := by
  rw [add_high,zero_add]

theorem lo_add (x y : D) : lo (x+y) = lo x + lo y := by
  have hl (u : D) : lo u = (u.val:Q) := by simp [lo,digit]
  rw [hl,hl,hl,ZMod.val_add]
  rw [← Nat.cast_add,ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (by simp [sq])]

end

/-! ## The upper equation with the lower response retained -/

section
variable {q d : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "D" => ZMod (q^2)
local notation "Ks" => Bits d
local notation "V" => Fin d → ZMod q
local notation "W" => Fin d → ZMod (q^2)
local notation "X" => (Fin d → ZMod q) × ZMod q
local notation "Y" => (Fin d → ZMod (q^2)) × ZMod (q^2)

def upper (a : W) : V := fun i ↦ hi (a i)
def lower (a : W) : V := fun i ↦ lo (a i)

def together (a b : V) : W := fun i ↦ HighWord.join (a i) (b i)

theorem upper_together (a b : V) : upper (together a b) = b :=
  funext fun _ ↦ hi_join _ _

theorem lower_together (a b : V) : lower (together a b) = a :=
  funext fun _ ↦ lo_join _ _

def masks : (W) ≃ (V) × (V) where
  toFun x := (lower x,upper x)
  invFun x := together x.1 x.2
  left_inv x := funext fun i ↦ join_parts (x i)
  right_inv x := Prod.ext (lower_together x.1 x.2) (upper_together x.1 x.2)

def lift (x z : X) : Y := (together x.1 z.1,HighWord.join x.2 z.2)

def project (x : Y) : X := (upper x.1,hi x.2)

theorem project_lift (x z : X) : project (lift x z) = z :=
  Prod.ext (upper_together _ _) (hi_join _ _)

def lowSum (s : Ks) (a : W) (z : D) := lo (RadixDrift.sum s a z)
def highSum (s : Ks) (a : W) (z : D) := RadixDrift.sum s (upper a) (hi z)

theorem high_carry (s : Ks) (a : W) (z : D) :
    ∃ c : ℕ, c ≤ d ∧ hi (RadixDrift.sum s a z) = highSum s a z + (c : Q) := by
  have h := RadixDrift.coordinate (show q^2 = q^2 from rfl) s a z (1 : Fin 2)
  exact h

theorem equation (s : Ks) (a : W) (z : D) (x : Q) :
    ∃ c : ℕ, c ≤ d+1 ∧ ∀ e : Q,
      RadixDrift.sum s a z + HighWord.join x e =
        HighWord.join (lowSum s a z + x) (highSum s a z + (c:Q) + e) := by
  obtain ⟨u,hu,he⟩ := high_carry s a z
  let h := RadixDrift.sum s a z
  obtain ⟨v,hv,hh⟩ := WordPacking.plus (j := 1) (dvd_refl (q^2)) h (HighWord.join x 0)
  change hi (h + HighWord.join x 0) = hi (RadixDrift.sum s a z) + hi (HighWord.join x 0) + v at hh
  rw [he,hi_join,add_zero] at hh
  refine ⟨u+v,by omega,fun e ↦ ?_⟩
  rw [join_lower x e,← add_assoc,add_parts,lo_add,lo_join,hh,Nat.cast_add,add_assoc (highSum s a z)]
  rfl

end

/-! ## Removing the upper carry at every fixed lower mask and pad -/

section
variable {q d : ℕ} [NeZero q]
local notation "Q" => ZMod q
local notation "D" => ZMod (q^2)
local notation "Ks" => Bits d
local notation "W" => Fin d → ZMod (q^2)
local notation "mag" x:arg => Int.natAbs (LatticeCrypto.centeredRepr x)

variable (p L r t : ℕ)
local notation "noiseVec" => Fin L → ZMod q
local notation "Test" => ((Fin d → ZMod (q^2)) × ZMod (q^2)) → ProbComp Bool

def bump (p : ℕ) (x : noiseVec) := collect p (RadixDrift.offset q L r + x)

def raw (s : Ks) (a : W) (z : D) (x : Q) (F : Test) : ProbComp Bool := do
  let e ← coins q L r t
  F (a,RadixDrift.sum s a z + HighWord.join x (bump L r p e))

def clean (s : Ks) (a : W) (z : D) (u : Q) (F : Test) : ProbComp Bool := do
  let e ← coins q L r t
  F (a,HighWord.join u (highSum s a z + bump L r p e))

theorem first (h : 0 < L) (c : ℕ) :
    ∃ e : noiseVec, (∀ i, mag (e i) ≤ c) ∧ collect p e = (c : Q) := by
  let i : Fin L := ⟨0,h⟩
  refine ⟨Pi.single i (c : Q),fun j ↦ ?_,?_⟩
  · rw [Pi.single_apply]
    split
    · exact centeredRepr_natCast_natAbs_le _
    exact (show mag (0:Q) ≤ 0 by simpa using centeredRepr_natCast_natAbs_le (q := q) 0).trans
      (Nat.zero_le c)
  rw [collect,Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp [i]
  intro j _ hj
  simp [Pi.single_eq_of_ne hj]

theorem fixed (h : 0 < L) (s : Ks) (a : W) (z : D) (x : Q) (F : Test) :
    |yes (raw p L r t s a z x F) - yes (clean p L r t s a z (lowSum s a z + x) F)| ≤
      Reduction.loss L r t (d+1) := by
  obtain ⟨c,hc,he⟩ := HighWord.equation s a z x
  obtain ⟨e,hb,hh⟩ := first (q := q) p L h c
  let K : noiseVec → ProbComp Bool := fun f ↦
    F (a,HighWord.join (lowSum s a z+x) (highSum s a z + collect p f))
  have hd := Affine.Lossy.flood r t (d+1) (RadixDrift.offset q L r) e
    (fun j ↦ (hb j).trans hc) K
  have hf (m : noiseVec) : RadixDrift.sum s a z + HighWord.join x (bump L r p m) =
      HighWord.join (lowSum s a z+x)
        (highSum s a z + collect p (RadixDrift.offset q L r + e + m)) := by
    rw [he,bump,RadixDrift.collect_add,RadixDrift.collect_add,RadixDrift.collect_add,hh]
    congr 1
    abel
  refine le_trans (le_of_eq ?_) ((abs_probOutput_toReal_sub_le_tvDist _ _).trans hd)
  simp only [yes,raw,clean,hf,coins,K]
  rfl

end

end FormalProof4FHE.LWE.GSWOneCircular.HighWord

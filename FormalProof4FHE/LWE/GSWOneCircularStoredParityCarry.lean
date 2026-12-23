import FormalProof4FHE.LWE.GSWOneCircularStoredParityCover

/-! # Replacing a fresh public body by an exact linear equation on the high mask digits -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Carry
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open LatticeCrypto
open scoped Classical

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "j₀" => Swap.first k

def bits (j : ℕ) := scale j ^ 2 - j
def block (j : ℕ) := 2 ^ bits j

local notation "W" => block k

theorem pos : 0 < W := by unfold block; positivity

theorem factor : 2 ^ k * W = modulus k := by
  unfold block bits modulus
  rw [← pow_add,Nat.add_sub_of_le]
  unfold scale
  nlinarith

theorem twice (hk : 1 ≤ k) : W = 2 * wideRadius k := by
  apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^k)
  rw [factor,← mul_assoc,← pow_succ]
  exact (radius_eq k hk).symm

def total (s : Secret k) (A : AType) :=
  ∑ i, if s i then (A i j₀).val / W else 0

def rem (s : Secret k) (A : AType) :=
  ∑ i, if s i then (A i j₀).val % W else 0

def hint (s : Secret k) (A : AType) : R := ↑(total k s A % 2^k * W)

def truncate (b : R) : R := ↑(b.val / W * W)

theorem embed (a : ℕ) :
    (↑(a % 2^k * W) : R) = ↑(a * W) := by
  rw [← Nat.mul_mod_mul_right, factor,ZMod.natCast_mod]

theorem decompose (s : Secret k) (A : AType) :
    (binaryEmbed s ᵥ* A) j₀ = hint k s A + ↑(rem k s A) := by
  rw [vecMul,dotProduct,hint,embed,total,rem,Finset.sum_mul,Nat.cast_sum,Nat.cast_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases h : s i
  · simp [binaryEmbed,h]
  · simp only [binaryEmbed,h,ite_true,one_mul,← Nat.cast_add]
    rw [mul_comm,add_comm,Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem rem_bound (s : Secret k) (A : AType) : rem k s A ≤ N * W := by
  refine le_trans (b := ∑ _ : Fin N, W) (Finset.sum_le_sum fun i _ ↦ ?_) (by simp)
  split
  · exact (Nat.mod_lt _ (pos k)).le
  exact Nat.zero_le _

theorem carry (hk : 1 ≤ k) (s : Secret k) (A : AType) (e : R)
    (he : e ∈ support (fresh k)) :
    ∃ t : Fin ((N+2)*W), (binaryEmbed s ᵥ* A) j₀ + e =
      hint k s A + ((↑t.val : R) - ↑W) := by
  have h := fresh_bound k e he
  have hp := pos k
  have hw := twice k hk
  have hr := rem_bound k s A
  let z : ℤ := ↑(rem k s A) + centeredRepr e + ↑W
  have hz : 0 ≤ z := by unfold z; omega
  refine ⟨⟨z.toNat,by rw [add_mul]; unfold z; omega⟩,?_⟩
  rw [decompose,add_assoc]
  have hc := congrArg (fun x : ℤ ↦ (x : R)) (Int.toNat_of_nonneg hz)
  simp only [Int.cast_natCast,z,Int.cast_add,← centeredRepr_intCast] at hc
  simp only [z,hc,add_sub_cancel_right]

theorem trunc (s : Secret k) (A : AType) (t : ℕ) :
    truncate k (hint k s A + ↑t) = hint k s A + ↑(t / W * W) := by
  let a := total k s A + t / W
  have ht : hint k s A + ↑t = (↑(t % W + a % 2^k * W) : R) := by
    rw [Nat.cast_add,embed,hint,embed]
    unfold a
    rw [add_mul,Nat.cast_add,add_left_comm,← Nat.cast_add (t % W),mul_comm (t / W),Nat.mod_add_div]
  have hlt : t % W + a % 2^k * W < modulus k := by
    rw [← factor]
    have hd := Nat.mul_le_mul_right W (Nat.succ_le_of_lt
      (Nat.mod_lt a (by positivity : 0 < 2^k)))
    rw [Nat.succ_mul] at hd
    have := Nat.mod_lt t (pos k)
    omega
  rw [ht,truncate,ZMod.val_natCast_of_lt hlt,Nat.add_mul_div_right _ _ (pos k),
    Nat.div_eq_of_lt (Nat.mod_lt _ (pos k)),zero_add,embed,hint,embed]
  simp only [a,add_mul,Nat.cast_add]

open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

theorem wire (x : R) (i : Fin (width k)) :
    (word (width k) (truncate k x)).getLsbD i =
      if bits k ≤ i.val then (word (width k) x).getLsbD i else false := by
  have hx : x.val / W * W < modulus k := (Nat.div_mul_le_self _ _).trans_lt x.val_lt
  simp only [word,truncate,ZMod.val_natCast_of_lt hx,BitVec.getLsbD_ofNat]
  simp only [block,
    Nat.testBit_mul_two_pow,Nat.testBit_div_two_pow]
  by_cases hi : bits k ≤ i.val
  · simp [hi,Nat.sub_add_cancel hi]
  simp [hi]

def edit (g : R → R) (v : View k) : View k :=
  let a := IntervalCover.Circuit.Gates.Decode.unpack (native k) (publicSamples k) v
  storeTranscript (native k) (a.1, Function.update a.2 j₀ (g (a.2 j₀)))

theorem patch (g : R → R) (v : View k) (A : AType) (b : R) :
    edit k g (Exterior.patch k v A b) = Exterior.patch k v A (g b) := by
  simp [edit,Digits.Exterior.patch,IntervalCover.Circuit.Gates.Decode.unpack,
    readView_storeTranscript]

abbrev Offset (j : ℕ) := Fin ((dimension j + 2) * block j)
abbrev IndexAt (j : ℕ) := Fin (dimension j + 2)

def unroll (t : Offset k) (b : R) := b + (↑t.val - (↑W : R))

def roll (i : IndexAt k) (b : R) := truncate k (b + ↑W) + (-(↑(i.val * W) : R))

theorem recover (hk : 1 ≤ k) (s : Secret k) (A : AType) (e : R)
    (he : e ∈ support (fresh k)) :
    ∃ i : IndexAt k, roll k i ((binaryEmbed s ᵥ* A) j₀ + e) = hint k s A := by
  obtain ⟨t,ht⟩ := carry k hk s A e he
  refine ⟨⟨t.val / W,(Nat.div_lt_iff_lt_mul (pos k)).mpr t.isLt⟩,?_⟩
  rw [roll,ht,add_assoc,sub_add_cancel,trunc]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.Carry

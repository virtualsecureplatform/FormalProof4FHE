import FormalProof4FHE.LWE.GSWOneCircularStoredParityRelation

/-! # A homogeneous public system with binary unknowns -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinarySystem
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


local notation "q" => modulus k

local notation "L" => TopBit.length k
local notation "atRow" => TopBit.row k
local notation "H" => modulus k / 2

open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Fingerprint (delta bad failures)
local notation "read" => unpack (native k) (publicSamples k)
local notation "Q" => StoredParity.signal (native k) (publicSamples k)
local notation "avg" => Conditional.mean k
local notation "E" => ProbComp.sampleIID M (fresh k)


def value {d : ℕ} (u : Bits d) : ℕ := ∑ i : Fin d, if u i then 2^i.val else 0

theorem range {d : ℕ} (u : Bits d) : value u < 2^d := by
  induction d with
  | zero => simp [value]
  | succ d ih =>
    have h := ih (fun i ↦ u i.castSucc)
    unfold value at *
    rw [Fin.sum_univ_castSucc,pow_succ]
    simp only [Fin.val_castSucc,Fin.val_last] at *
    split <;> omega

theorem repr (d a : ℕ) (ha : a < 2^d) : ∃ u : Bits d, value u = a := by
  induction d generalizing a with
  | zero =>
    refine ⟨fun _ ↦ false, ?_⟩
    simp [value,show a = 0 by simpa using ha]
  | succ d ih =>
    rw [pow_succ] at ha
    obtain ⟨u,hu⟩ := ih (if a < 2^d then a else a - 2^d) (by split <;> omega)
    refine ⟨Fin.snoc u (decide (2^d ≤ a)), ?_⟩
    unfold value at *
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc,Fin.snoc_last,Fin.val_castSucc,Fin.val_last,decide_eq_true_eq]
    split <;> split at hu <;> omega

theorem empty {d : ℕ} (u : Bits d) (hu : value u = 0) : u = fun _ ↦ false := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)).mp hu i
    (Finset.mem_univ i)
  cases hi : u i <;> simp [hi] at *

def width := scale k ^ 2 - 1

theorem half : 2^(width k) = H := by
  have h : scale k ^ 2 = width k + 1 := by
    unfold width
    have : 0 < scale k ^ 2 := by unfold scale; positivity
    omega
  unfold modulus
  rw [h,pow_succ,Nat.mul_div_cancel _ (by decide : 0 < 2)]

def shift (b : Bool) : R := if b then 0 else ↑H

theorem digit (b : Bool) (z : R) :
    b = TopBit.tag k z ↔ ∃ u : Bits (width k), z + shift k b = (↑(value u) : R) := by
  have ht : b = TopBit.tag k z ↔ TopBit.tag k (z + shift k b) = true := by
    cases b <;> simp [shift,TopBit.flip]
  rw [ht,TopBit.tag,decide_eq_true_eq,← half]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := repr _ _ h
    exact ⟨u,by rw [hu,ZMod.natCast_zmod_val]⟩
  rintro ⟨u,hu⟩
  have hv := range u
  rw [hu,ZMod.val_natCast_of_lt (by rw [half] at hv; have := TopBit.even k; omega)]
  exact hv

def bit (b : Bool) : R := if b then 1 else 0

structure Extra where
  flag : Bool
  complement : Secret k
  pick : Secret k
  rest : Secret k
  slack : Fin L → Bits (width k)

def zero : Extra k :=
  ⟨false,Swap.fallback k,Swap.fallback k,Swap.fallback k,fun _ _ ↦ false⟩

def System (v : View k) (t : Secret k) (x : Extra k) : Prop :=
  (t,x) ≠ (Swap.fallback k,zero k) ∧
  Kernel.code k t (read v).1 = 0 ∧
  (∀ i, bit k (t i) + bit k (x.complement i) = bit k x.flag) ∧
  (∀ i, bit k (x.pick i) + bit k (x.rest i) = bit k (t i)) ∧
  (∑ i, bit k (x.pick i)) = bit k x.flag ∧
  ∀ j, TopBit.phase k t (read v).1 j +
    shift k (TopBit.tag k ((read v).2 (atRow j))) * bit k x.flag = ↑(value (x.slack j))

theorem small (hk : 1 ≤ k) : 2 < q := by
  unfold modulus scale
  exact lt_of_eq_of_lt (pow_one 2).symm (Nat.pow_lt_pow_right (by decide) (by nlinarith))

theorem pair (hk : 1 ≤ k) (a b : Secret k)
    (h : ∀ i, bit k (a i) + bit k (b i) = 0) :
    a = Swap.fallback k ∧ b = Swap.fallback k := by
  have hp (i : Fin N) : a i = false ∧ b i = false := by
    have hh := h i
    have hq := small k hk
    have hn (m : ℕ) (hm : m ≤ 2) (he : (↑m : R) = 0) : m = 0 := by
      have := congrArg ZMod.val he
      rwa [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at this
    have he : (if a i then 1 else 0 : ℕ) + (if b i then 1 else 0 : ℕ) = 0 := by
      apply hn _ (by split_ifs <;> omega)
      simpa [bit] using hh
    cases ha : a i <;> cases hb : b i <;> simp [ha,hb] at *
  exact ⟨funext fun i ↦ (hp i).1,funext fun i ↦ (hp i).2⟩

theorem flag (hk : 1 ≤ k) (v : View k) (t : Secret k) (x : Extra k)
    (h : System k v t x) : x.flag = true := by
  rcases x with ⟨b,c,p,r,u⟩
  cases b
  · obtain ⟨hn,_,hc,hp,_,hu⟩ := h
    obtain ⟨rfl,rfl⟩ := (pair k hk t c hc).imp Eq.symm Eq.symm
    obtain ⟨rfl,rfl⟩ := (pair k hk p r hp).imp Eq.symm Eq.symm
    have hz : u = fun _ _ ↦ false := by
      funext j
      apply empty
      have ha := hu j
      simp [Swap.fallback,TopBit.phase,vecMul,dotProduct,binaryEmbed,bit] at ha
      have hv := range (u j)
      rw [half] at hv
      have he := congrArg ZMod.val ha.symm
      rwa [ZMod.val_natCast_of_lt (by have := TopBit.even k; omega),ZMod.val_zero] at he
    subst u
    exact (hn rfl).elim
  rfl

theorem projection (hk : 1 ≤ k) (v : View k) (t : Secret k) :
    (∃ x, System k v t x) ↔ Relation.Valid k v t := by
  constructor
  · rintro ⟨x,h⟩
    have hb := flag k hk v t x h
    obtain ⟨_,he,_,hp,hs,hu⟩ := h
    have ht : t ≠ Swap.fallback k := by
      rintro rfl
      have hz := (pair k hk _ _ hp).1
      have hq := small k hk
      have hn : (1:R) ≠ 0 := by
        have : Fact (1 < q) := ⟨by omega⟩
        exact one_ne_zero
      simp [hz,Swap.fallback,hb,bit,Ne.symm hn] at hs
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht,he⟩,fun j ↦ (digit k _ _).mpr
      ⟨x.slack j,?_⟩⟩
    simpa [hb,bit] using hu j
  rintro ⟨ht,hu⟩
  obtain ⟨_,hn,he⟩ := Finset.mem_filter.mp ht
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  have hit : t i = true := by simpa [Swap.fallback] using hi
  choose u hu' using fun j ↦ (digit k _ _).mp (hu j)
  refine ⟨⟨true,fun l ↦ !(t l),fun l ↦ decide (l = i),fun l ↦ if l = i then false else t l,u⟩,
    fun h ↦ hn (congrArg Prod.fst h),he,?_,?_,?_,?_⟩
  · intro l; cases h : t l <;> simp [h,bit]
  · intro l; by_cases h : l = i <;> simp [h,hit,bit]
  · simp [bit]
  intro j
  simpa [bit] using hu' j

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Digits.BinarySystem

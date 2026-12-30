import FormalProof4FHE.LWE.GSWOneCircularLevelAccuracySecurity

/-! # Public rounding of the approximate product table -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LevelRound
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction hiding fixed
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open GSWQuadraticPreimageGSW

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary
open TFHE.NoiseBounds
open NativeTriangle (low)
open IntervalCover (noise)
open FreeSet (aux)
open ActiveSet (Full)
open Tangent.Clique.Direct.Reorder.Block.Fixed Extrapolate
open PhaseBatch (phase)
open LevelMoment (success)

open IntervalTriangle (signals)

/-! ## A public projection to phases with zero low bits -/

section
variable (k z : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "r" => (width (FreeSet.index k) / 3)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "p" => modulus (FreeSet.index k)
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "S" => IntervalTriangle.signals k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "lo" => NativeTriangle.low (IntervalTriangle.small_split k)

def clear (x : ZMod p) : ZMod p := ((v * (x.val / v) : ℕ) : ZMod p)

theorem clear_val (x : ZMod p) : (clear k x).val = v * (x.val / v) :=
  ZMod.val_natCast_of_lt ((Nat.mul_div_le _ _).trans_lt x.val_lt)

theorem clear_low (x : ZMod p) : lo (clear k x) = 0 := by
  rw [NativeTriangle.low_apply,clear_val,Nat.cast_mul,ZMod.natCast_self,zero_mul]

theorem clear_close (x : ZMod p) : (mag (x - clear k x)).natAbs ≤ v := by
  have h : x - clear k x = ((x.val % v : ℕ) : ZMod p) := by
    rw [sub_eq_iff_eq_add',clear,← Nat.cast_add,Nat.div_add_mod,ZMod.natCast_zmod_val]
  rw [h]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.mod_lt _ (by positivity)).le

def project (X : Tr) : Tr :=
  (Matrix.of fun i j ↦ clear k (X.1 i j), fun j ↦ clear k (X.2 j))

theorem zero (s : Ks) (X : Tr) (i : Fin n) :
    lo (phase k s (project k X) i) = 0 := by
  simp only [PhaseBatch.phase,project,Pi.sub_apply,vecMul,dotProduct,Matrix.of_apply,map_sub,map_sum,
    map_mul,clear_low,mul_zero,Finset.sum_const_zero,sub_zero]

theorem close (s : Ks) (X : Tr) (i : Fin n) :
    (mag ((phase k s X - phase k s (project k X)) i)).natAbs ≤ (d+1)*v := by
  have h : phase k s X - phase k s (project k X) =
      X.2 - (project k X).2 - binaryEmbed s ᵥ* (X.1 - (project k X).1) := by
    rw [vecMul_sub]
    unfold PhaseBatch.phase
    abel
  rw [h,Pi.sub_apply,add_mul,one_mul,add_comm]
  exact (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (clear_close k (X.2 i))
    (HelperEntropy.inner_bound s _ v (fun row j ↦ clear_close k (X.1 row j)) i))

theorem image_bit (row : Option (Fin d)) (j : Fin n) (t : Fin w) (X : Tr) :
    Circuit.bit (row,j,t) (project k X) =
      (decide (t.val ≥ r) && Circuit.bit (row,j,t) X) := by
  have ht (x : ZMod p) : (word w (clear k x)).getLsbD t =
      (decide (t.val ≥ r) && (word w x).getLsbD t) := by
    simp only [word,BitVec.getLsbD_ofNat,clear_val,Nat.testBit_two_pow_mul,
      Nat.testBit_div_two_pow,decide_eq_true t.isLt,Bool.true_and]
    by_cases h : t.val ≥ r
    · rw [Nat.sub_add_cancel h]
    · simp [h]
  cases row with
  | none => exact ht (X.2 j)
  | some i => exact ht (X.1 i j)

theorem wires : Builds S (pull (project k) S) 0 := by
  have h := Builds.parallel (Builds.wires (Set.Subset.rfl (s := S))) (Builds.constant S false)
  refine h.series («n» := 0) (.wires ?_)
  rintro _ ⟨_,⟨⟨row,j,t⟩,rfl⟩,rfl⟩
  by_cases ht : t.val ≥ r
  · left
    refine ⟨(row,j,t),?_⟩
    funext X
    simp only [Function.comp_apply,image_bit,decide_eq_true ht,Bool.true_and]
  right
  apply Set.mem_singleton_iff.mpr
  funext X
  simp [image_bit,ht]

end

/-! ## The projected error fits inside the level budget -/

section
variable (k z : ℕ)
local notation "v" => 2^(width (FreeSet.index k)/3)
local notation "q" => modulus k
local notation "d" => aux k
local notation "B" => narrowPrecision (FreeSet.index k)
local notation "D" => 2^(width (FreeSet.index k) - 2*z)
local notation "Ks" => Bits (aux k)
local notation "Tr" => IntervalTriangle.Table k
local notation "S" => IntervalTriangle.signals k
local notation "mag" => LatticeCrypto.centeredRepr
local notation "trial" s:arg => Tangent.Twin.fixed (narrow (FreeSet.index k)) (Nat.choose (aux k) 2) s
local notation "Z" => Triangle.signal («q» := modulus (FreeSet.index k)) (width (FreeSet.index k) - z)

theorem levels (c t : ℕ) :
    ∀ᶠ i in atTop, t * Query.depth c i ≤ width (FreeSet.index i)/3 := by
  filter_upwards [LevelAccuracy.room (Query.poly c ^ t)] with i hi
  rw [Polynomial.eval_pow] at hi
  have h : 2^Query.depth c i ≤ (Query.poly c).eval i := by
    have := Query.depth_upper c i
    omega
  rw [mul_comm]
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_mul]
  exact (Nat.pow_le_pow_left h _).trans hi

def Room := B + (d+1)*v + D/2 ≤ D

theorem ample (c : ℕ) : ∀ᶠ i in atTop, Room i (Query.depth c i) := by
  filter_upwards [levels c 2,IntervalTriangle.enough,
    LevelAccuracy.room (2*(2*(Polynomial.X+1)^5 + 2))] with i hi hb hh
  have hd := IntervalTriangle.room i
  rw [dim_formula] at hd
  simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_ofNat,
    Polynomial.eval_pow,Polynomial.eval_X] at hh
  let t := width (FreeSet.index i) / 3
  have h : 2*(aux i+2) ≤ 2^t := by dsimp [t]; omega
  have hm : 2*(aux i+2)*2^t ≤ 2^(width (FreeSet.index i) - 2*Query.depth c i) := by
    refine (Nat.mul_le_mul_right _ h).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by dsimp [t]; omega)
  rw [mul_assoc,add_mul] at hm
  unfold Room
  dsimp [t] at hm
  rw [add_mul]
  omega

def Near (s : Ks) (X : Tr) : Prop :=
  ∀ i, (mag ((phase k s X - Z s) i)).natAbs ≤ D/2

theorem accurate (h : Room k z) {s : Ks} {X : Tr} (hx : Near k z s X) :
    LevelMoment.Accurate k z s (project k X) := by
  refine ⟨fun i ↦ ?_,zero k s X⟩
  have he : phase k s (project k X) - Z s =
      (phase k s X - Z s) - (phase k s X - phase k s (project k X)) := by abel
  rw [he,Pi.sub_apply]
  refine le_trans (Nat.add_le_add_left ((centeredRepr_sub_natAbs_le _ _).trans
    (Nat.add_le_add (hx i) (close k s X i))) _) ?_
  rw [add_comm (D/2),← add_assoc]
  exact h

noncomputable def hit (s : Ks) (X : Tr) : ℝ := if Near k z s X then 1 else 0

noncomputable def rate (U : Tr → Tr) :=
  𝔼 s : Ks, expectation (trial s) fun X ↦ hit k z s (U X)

theorem preserve (h : Room k z) (U : Tr → Tr) :
    rate k z U ≤ success k z (project k ∘ U) := by
  refine Finset.expect_le_expect fun s _ ↦ UniversalShuffle.integrate _ fun X ↦ ?_
  unfold hit LevelMoment.mark
  by_cases hx : Near k z s (U X)
  · simp [hx,accurate k z h hx]
  rw [ite_eq_right hx]
  split <;> norm_num

theorem circuit {U : Tr → Tr} {m : ℕ} (h : Builds S (pull U S) m) :
    Builds S (pull (project k ∘ U) S) m := by
  simpa only [pull,Set.image_image,Function.comp_assoc,Nat.add_zero] using
    h.series ((wires k).subst U)

end

/-- Inverse-polynomial success at polynomial relative accuracy, with
no low-bit restriction on the output. -/
def Programs : Prop :=
  ∀ c : ℕ, ∃ C L : Polynomial ℕ, ∀ᶠ i in atTop,
    ∃ U : IntervalTriangle.Table i → IntervalTriangle.Table i,
      Builds (signals i) (pull U (signals i)) (C.eval i) ∧
      1 ≤ ((L.eval i:ℕ):ℝ) * rate i (Query.depth c i) U

theorem programs (h : Programs) : LevelAccuracy.Programs := by
  apply LevelAccuracy.programs
  intro c
  obtain ⟨C,L,hc⟩ := h c
  refine ⟨C,L,?_⟩
  filter_upwards [hc,ample c] with i hi ha
  obtain ⟨U,hb,he⟩ := hi
  exact ⟨_,circuit i hb,he.trans (mul_le_mul_of_nonneg_left (preserve i _ ha U)
    (Nat.cast_nonneg _))⟩

theorem family (hl : OuterLWE.Secure FreeSet.index aux) (h : Programs) :
    Operational.Reusable noise ∧ Full :=
  LevelAccuracy.family hl (programs h)

end FormalProof4FHE.LWE.GSWOneCircular.LevelRound

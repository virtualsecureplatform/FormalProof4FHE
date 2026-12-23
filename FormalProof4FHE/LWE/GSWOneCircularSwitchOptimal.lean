import FormalProof4FHE.LWE.GSWOneCircularSwitchMargin

/-! # Sharp affine approximation of the retained pair table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Optimal
open GSWSelfKey GSWSampling Prediction Extrapolate Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle TFHE.NoiseBounds LatticeCrypto

variable {q d : ℕ} [NeZero q]
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)

theorem upper (b : ℕ) : ∃ Z : Tri, ∀ (s : Bits d) c,
    (centeredRepr (Triangle.signal (b+2) s c - inputPhase Z s c)).natAbs ≤ 2^b := by
  choose i j h hr using (Triangle.covers (n := d))
  let t := (2:ZMod q)^b
  let A : Matrix (Fin d) (Triangle.Index d) (ZMod q) :=
    Matrix.of fun l c ↦ (if l = i c then 2*t else 0) + (if l = j c then 2*t else 0)
  refine ⟨(A,fun _ ↦ t),fun s c ↦ ?_⟩
  have he : vecMul (binaryEmbed s) A c =
      binaryEmbed s (i c) * (2*t) + binaryEmbed s (j c) * (2*t) := by
    simp [vecMul,dotProduct,A,mul_add,Finset.sum_add_distrib,mul_ite]
  have hs := Triangle.signal_rank (q := q) (b+2) s _ _ (h c)
  rw [hr] at hs
  have ht : (centeredRepr t).natAbs ≤ 2^b := by
    simpa [t] using centeredRepr_natCast_natAbs_le (q := q) (2^b)
  have hh : (centeredRepr (-t)).natAbs ≤ 2^b := by
    rwa [centeredRepr_natAbs_neg]
  simp only [hs,inputPhase,Pi.sub_apply,he,pow_add]
  cases hi : s (i c) <;> cases hj : s (j c) <;>
    simp [binaryEmbed,hi,hj,t] <;> ring_nf <;> first | exact ht | exact hh

def face (i j : Fin d) (s : Bits d) (x y : Bool) : Bits d :=
  fun l ↦ if l = i then x else if l = j then y else s l

theorem lower (Z : Tri) (w B : ℕ) (hw : 2 * 2^w ≤ q)
    (i j : Fin d) (h : i < j) (s : Bits d)
    (hb : ∀ x y, (centeredRepr (Triangle.signal w (face i j s x y) (Triangle.rank i j h) -
      inputPhase Z (face i j s x y) (Triangle.rank i j h))).natAbs ≤ B) :
    2^w ≤ 4 * B := by
  let c := Triangle.rank i j h
  let f := face i j s
  let v := fun x y ↦ vecMul (binaryEmbed (f x y)) Z.1 c
  have hv : v true true - v true false = v false true - v false false := by
    simp only [v,vecMul,dotProduct,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hi : l = i <;> by_cases hj : l = j <;> simp only [binaryEmbed,f,face,hi,hj,h.ne',↓reduceIte,sub_self]
  let r := fun x y ↦ Triangle.signal w (f x y) c - inputPhase Z (f x y) c
  have he : (r true true - r true false) - (r false true - r false false) =
      -(2:ZMod q)^w := by
    have es (x y : Bool) : r x y = -(2^w * binaryEmbed (f x y) i * binaryEmbed (f x y) j) -
        (Z.2 c - v x y) := by
      simp only [r,c,Triangle.signal_rank,inputPhase,Pi.sub_apply,v]
    simp only [es]
    have hi (x y : Bool) : f x y i = x := by simp [f,face]
    have hj (x y : Bool) : f x y j = y := by simp [f,face,h.ne']
    simp only [binaryEmbed,hi,hj,↓reduceIte,Bool.false_eq_true]
    linear_combination hv
  have hm : (centeredRepr ((2:ZMod q)^w)).natAbs = 2^w := by
    have hp : 0 < (2:ℕ)^w := by positivity
    have hx : ((2:ZMod q)^w).val = 2^w := by
      rw [← Nat.cast_ofNat (R := ZMod q) (n := 2),← Nat.cast_pow,ZMod.val_natCast,
        Nat.mod_eq_of_lt (show 2^w < q by omega)]
    rw [centeredRepr_of_le (by rw [hx]; omega),hx,Int.natAbs_natCast]
  have ht (x : Bool) : (centeredRepr (r x true - r x false)).natAbs ≤ B+B :=
    (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hb x true) (hb x false))
  have ha := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (ht true) (ht false))
  rw [he,centeredRepr_natAbs_neg,hm] at ha
  omega

theorem criterion (k h w : ℕ) (hk : 7 ≤ k) (hw : w ≤ cutoff k) :
    (∃ Z, Fits k h (Triangle.signal w) (fun _ ↦ Z)) ↔ w ≤ exponent k h + 2 := by
  have ht : 8 ≤ scale k := by unfold scale; omega
  have hl : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  constructor
  · rintro ⟨Z,_,hb⟩
    have hd : 2 ≤ cubic k := by unfold cubic; exact le_trans (by decide : 2 ≤ 8^3) (Nat.pow_le_pow_left (by omega) _)
    have hq : 2 * 2^w ≤ modulus k := by
      rw [← pow_succ']
      unfold modulus
      exact Nat.pow_le_pow_right (by decide) (by unfold cutoff at hw; omega)
    have hn := lower Z w _ hq ⟨0,by omega⟩ ⟨1,by omega⟩ (by exact Nat.zero_lt_one)
      (fun _ ↦ false) (fun _ _ ↦ hb _ _)
    rw [show (4:ℕ) = 2^2 by decide,mul_comm,← pow_add] at hn
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hn
  intro ha
  have hm := fun s i ↦ (magnitude k w s i).trans (Nat.pow_le_pow_right (by decide) hw)
  by_cases hb : w ≤ exponent k h
  · refine ⟨0,hm,fun s i ↦ ?_⟩
    simpa [inputPhase] using (magnitude k w s i).trans (Nat.pow_le_pow_right (by decide) hb)
  by_cases hc : w = 1
  · refine ⟨(0,fun _ ↦ -1),hm,fun s i ↦ ?_⟩
    have hu := centeredRepr_natCast_natAbs_le (q := modulus k) 1
    simp only [Nat.cast_one] at hu
    simp [inputPhase,Triangle.signal,hc]
    split
    · rw [show (-(2:ZMod (modulus k)) + 1) = -1 by ring,centeredRepr_natAbs_neg]
      exact hu.trans (Nat.one_le_pow _ 2 (by decide))
    rw [zero_add]
    exact hu.trans (Nat.one_le_pow _ 2 (by decide))
  obtain ⟨Z,hZ⟩ := upper (d := cubic k) (q := modulus k) (w - 2)
  rw [show w - 2 + 2 = w by omega] at hZ
  exact ⟨Z,hm,fun s i ↦ (hZ s i).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem full_weight (k h : ℕ) (hk : 7 ≤ k) :
    ¬ ∃ Z, Fits k h (genuineSignal k) (fun _ ↦ Z) := by
  rw [genuineSignal,criterion k h _ hk le_rfl]
  have ht : 8 ≤ scale k := by unfold scale; omega
  have hl : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  unfold cutoff exponent
  omega

theorem quadratic {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {h : ℕ → ℕ} (hh : Slack h)
    (w : ℕ → ℕ) (hw : ∀ᶠ k in Filter.atTop, w k ≤ exponent k (h k) + 2) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (Triangle.source (w k) (narrow k) (cubic k)))) := by
  refine affine hl D hd hh (fun k ↦ Triangle.signal (w k)) ?_
  filter_upwards [hw,hh.1,Filter.eventually_ge_atTop 7] with k hk hs hk'
  have hr : w k ≤ cutoff k := by
    have : 8 ≤ scale k := by unfold scale; omega
    have : 4 * scale k ≤ scale k ^ 2 := by nlinarith
    unfold exponent at hk
    unfold cutoff
    omega
  exact (criterion k _ _ hk' hr).mpr hk

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Optimal

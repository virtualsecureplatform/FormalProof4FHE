import FormalProof4FHE.LWE.GSWOneCircularRoundCarryHalves

/-! # Equivalence by permuting the input wires -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RoundCarry
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)




open RoundTriangle (Report truncate report)
open Sketch (accept)

open RoundTriangle (maskWidth tail)
open HelperEntropy (join high)
open VectorOnly (useRange)
open NativeTriangle (place)

/-! ## The original and split reports are in bijection -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "P" => ZMod p
local notation "M" => ZMod m
local notation "A" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "L" => Recycle.Table (Recycle.Vec m d) (Nat.choose d 2)
local notation "H" => Recycle.Table (Recycle.Vec v d) (Nat.choose d 2)
local notation "Tr" => Report p y d
local notation "Pair" => Report m v d × BatchTranscript (ZMod v) d (Nat.choose d 2)
local notation "Ks" => Bits d

def unpack (m v : ℕ) (T : Tr) : Report m v d × BatchTranscript (ZMod v) d (d.choose 2) :=
  ((of fun i j ↦ ↑(T.1 i j).val,fun c ↦ ↑(T.2 c).val),
    (RoundOrdinary.projected m v T.1,truncate v v ∘ T.2))

theorem unpack_pack (hp : p = m*v) (hy : y = v*v) (X : Pair) :
    unpack m v (pack p y X) = X := by
  refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_)
  · ext i j
    exact (NativeTriangle.low_apply hp _).symm.trans
      (NativeTriangle.low_join hp (X.1.1 i j) (X.2.1 i j))
  · funext c
    exact (NativeTriangle.low_apply hy _).symm.trans
      (NativeTriangle.low_join hy (X.1.2 c) (X.2.2 c))
  · exact RoundOrdinary.extract hp X.1.1 X.2.1
  funext c
  exact RoundOrdinary.project hy (X.1.2 c) (X.2.2 c)

omit [NeZero v] in
theorem rebuild (hp : p = m*v) (x : P) :
    ((((x.val : M).val : ℕ) : P) + ((m*(truncate m v x).val:ℕ) : P)) = x := by
  have ht : x.val / m < v := (Nat.div_lt_iff_lt_mul (NeZero.pos _)).mpr
    (x.val_lt.trans_eq (hp.trans (Nat.mul_comm _ _)))
  simp only [truncate,ZMod.val_natCast,Nat.mod_eq_of_lt ht,← Nat.cast_add,
    Nat.mod_add_div,ZMod.natCast_zmod_val]

theorem pack_unpack (hp : p = m*v) (hy : y = v*v) (X : Tr) :
    pack p y (unpack m v X) = X := by
  refine Prod.ext ?_ ?_
  · ext i j
    exact rebuild hp (X.1 i j)
  funext c
  exact rebuild hy (X.2 c)

def equiv (hp : p = m*v) (hy : y = v*v) : Pair ≃ Tr :=
  ⟨pack p y,unpack m v,unpack_pack hp hy,pack_unpack hp hy⟩

theorem uniform (hp : p = m*v) (hy : y = v*v) (F : Tr → ProbComp Bool) :
    score ($ᵗ Pair) (F ∘ pack p y) = score ($ᵗ Tr) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (equiv hp hy) _ _ fun _ ↦ rfl

omit [NeZero y] in
theorem real (hp : p = m*v) (hm : m = z*v) (hy : y = v*v) {r : ℕ} (hr : v = 2^r)
    (s : Ks) (flag : Bool) (F : Tr → ProbComp Bool) :
    (𝔼 T : A, accept (F (report z y r s T flag))) =
    𝔼 X : L, 𝔼 D : H, accept ((F ∘ pack p y) (view z s X D flag)) := by
  rw [NativeTriangle.split_masks hp,Finset.expect_comm]
  simp only [packed hp hm hy hr,Function.comp_apply]

end

/-! ## Splitting an input word uses only existing wires -/

section

variable {p m v y z d : ℕ} [NeZero p] [NeZero m] [NeZero v] [NeZero y] [NeZero z]
local notation "P" => ZMod p
local notation "M" => ZMod m
local notation "V" => ZMod v

variable {w r : ℕ}

def wires (m v d w r : ℕ) : Signals
    (Report m v d × BatchTranscript (ZMod v) d (d.choose 2)) :=
  pull Prod.fst (RoundTriangle.wires m v d w r) ∪
    pull Prod.snd (RoundTriangle.wires v v d r r)

local notation "S" => RoundTriangle.wires p y d (w+r) (r+r)
local notation "R" => RoundCarry.wires m v d w r

omit [NeZero p] [NeZero m] in
theorem low_bit (hm : m = 2^w) (r : ℕ) (x : P) (j : Fin w) :
    (word (w+r) x).getLsbD j.val = (word w ((x.val : ℕ) : M)).getLsbD j.val := by
  simp only [word,BitVec.getLsbD_ofNat,ZMod.val_natCast,hm,Nat.testBit_mod_two_pow,
    decide_eq_true j.isLt,decide_eq_true (show j.val < w+r by omega),Bool.true_and]

omit [NeZero p] [NeZero m] [NeZero v] in
theorem top_bit (hm : m = 2^w) (hv : v = 2^r) (x : P) (j : Fin r) :
    (word (w+r) x).getLsbD (j.val+w) = (word r (truncate m v x)).getLsbD j.val := by
  simp only [word,truncate,BitVec.getLsbD_ofNat,ZMod.val_natCast,hm,hv,Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow,decide_eq_true j.isLt,decide_eq_true (show j.val+w < w+r by omega),
    Bool.true_and]

omit [NeZero p] [NeZero m] [NeZero v] [NeZero y] in
theorem unpack_size (hm : m = 2^w) (hv : v = 2^r) :
    Builds S (pull (unpack m v) R) 0 := by
  apply Builds.wires
  rintro _ ⟨_,h,rfl⟩
  rcases h with ⟨_,⟨⟨i,c,a⟩,rfl⟩|⟨⟨c,a⟩,rfl⟩,rfl⟩|⟨_,⟨⟨i,c,a⟩,rfl⟩|⟨⟨c,a⟩,rfl⟩,rfl⟩
  · exact Or.inl ⟨(i,c,⟨a.val,by omega⟩),funext fun X ↦ low_bit hm r (X.1 i c) a⟩
  · exact Or.inr ⟨(c,⟨a.val,by omega⟩),funext fun X ↦ low_bit hv r (X.2 c) a⟩
  · exact Or.inl ⟨(i,c,⟨a.val+w,by omega⟩),funext fun X ↦ top_bit hm hv (X.1 i c) a⟩
  exact Or.inr ⟨(c,⟨a.val+r,by omega⟩),funext fun X ↦ top_bit hv hv (X.2 c) a⟩

theorem pack_size (hp : p = m*v) (hy : y = v*v) (hm : m = 2^w) (hv : v = 2^r) :
    Builds R (pull (pack p y) S) 0 := by
  apply Builds.wires
  rintro _ ⟨_,⟨⟨i,c,a⟩,rfl⟩|⟨⟨c,a⟩,rfl⟩,rfl⟩
  · by_cases ha : a.val < w
    · refine Or.inl ⟨_,Or.inl ⟨(i,c,⟨a.val,ha⟩),rfl⟩,?_⟩
      funext X
      have hx : ((unpack m v (pack p y X)).1.1 i c) = X.1.1 i c := by rw [unpack_pack hp hy]
      change (((pack p y X).1 i c).val : M) = X.1.1 i c at hx
      have h := low_bit hm r ((pack p y X).1 i c) ⟨a.val,ha⟩
      rw [hx] at h
      exact h.symm
    refine Or.inr ⟨_,Or.inl ⟨(i,c,⟨a.val-w,by omega⟩),rfl⟩,?_⟩
    funext X
    have hx : (unpack m v (pack p y X)).2.1 i c = X.2.1 i c := by rw [unpack_pack hp hy]
    change truncate m v ((pack p y X).1 i c) = X.2.1 i c at hx
    have h := top_bit hm hv ((pack p y X).1 i c) ⟨a.val-w,by omega⟩
    simp only [hx,Nat.sub_add_cancel (le_of_not_gt ha)] at h
    exact h.symm
  by_cases ha : a.val < r
  · refine Or.inl ⟨_,Or.inr ⟨(c,⟨a.val,ha⟩),rfl⟩,?_⟩
    funext X
    have hx : (unpack m v (pack p y X)).1.2 c = X.1.2 c := by rw [unpack_pack hp hy]
    change (((pack p y X).2 c).val : V) = X.1.2 c at hx
    have h := low_bit hv r ((pack p y X).2 c) ⟨a.val,ha⟩
    rw [hx] at h
    exact h.symm
  refine Or.inr ⟨_,Or.inr ⟨(c,⟨a.val-r,by omega⟩),rfl⟩,?_⟩
  funext X
  have hx : (unpack m v (pack p y X)).2.2 c = X.2.2 c := by rw [unpack_pack hp hy]
  change truncate v v ((pack p y X).2 c) = X.2.2 c at hx
  have h := top_bit hv hv ((pack p y X).2 c) ⟨a.val-r,by omega⟩
  simp only [hx,Nat.sub_add_cancel (le_of_not_gt ha)] at h
  exact h.symm

end

end FormalProof4FHE.LWE.GSWOneCircular.RoundCarry

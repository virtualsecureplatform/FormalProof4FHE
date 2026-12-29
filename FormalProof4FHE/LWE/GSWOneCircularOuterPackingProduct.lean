import FormalProof4FHE.LWE.GSWOneCircularPackedTriangleReduction

/-! # Covering all strict pairs by a product of two packed linear forms -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.OuterPacking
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
open GSWQuadraticPreimageGSW
open RoundTriangle (maskWidth tail)
open WordPacking (digit)
open PackedTriangle (Matches Plan Ready)

/-! ## An outer product with a distinct radix position for every pair in a rectangle -/

section

variable {q p a b r c d : ℕ} [NeZero q] [NeZero p]
local notation "P" => ZMod p
local notation "grid" => Fin (a*b)

def scatter (p u : ℕ) (s : Bits a) := ∑ i, if s i then p^(u*i.val) else 0

def values (z : P) (s : Bits a) (t : Bits b) (j : grid) : P :=
  if s (finProdFinEquiv.symm j).1 && t (finProdFinEquiv.symm j).2 then z else 0

def tile (q : ℕ) (z : P) (s : Bits a) (t : Bits b) : ZMod q :=
  ↑z.val * ↑(scatter p b s) * ↑(scatter p 1 t)

omit [NeZero p] in
theorem integer (z : P) (s : Bits a) (t : Bits b) :
    WordPacking.number (values z s t) 0 = z.val * scatter p b s * scatter p 1 t := by
  rw [WordPacking.number,mul_zero,add_zero,
    ← finProdFinEquiv.sum_comp (fun j ↦ p^j.val * (values z s t j).val),Fintype.sum_prod_type]
  have hx : z.val * scatter p b s = ∑ i, z.val * (if s i then p^(b*i.val) else 0) := by
    rw [scatter,Finset.mul_sum]
  rw [hx,Finset.sum_mul,scatter]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [finProdFinEquiv_apply_val,values,Equiv.symm_apply_apply,pow_add,one_mul]
  cases s i <;> cases t j <;> simp
  ring

omit [NeZero q] in
theorem lookup (h : p^(a*b) ∣ q) (z : P) (s : Bits a) (t : Bits b) (i : Fin a) (j : Fin b) :
    digit p (finProdFinEquiv (i,j)).val (tile q z s t) = if s i && t j then z else 0 := by
  have ht : tile q z s t = ↑(WordPacking.number (values z s t) 0) := by
    rw [integer,Nat.cast_mul,Nat.cast_mul]
    rfl
  rw [ht,WordPacking.unpack h]
  simp [values]

end

/-! ## Assigning all strict pairs to the entries and digits of the outer product -/

section

variable {q p a b r c d : ℕ} [NeZero q] [NeZero p]
local notation "P" => ZMod p
local notation "grid" => Fin (a*b)
local notation "address" => Fin (r*c)
local notation "leftMap" => Fin d ↪ Fin r × Fin a
local notation "rightMap" => Fin d ↪ Fin c × Fin b
local notation "slots" => Fin (d.choose 2) ↪ Fin (r*c) × Fin (a*b)

def locate (X : leftMap) (Y : rightMap) (i j : Fin d) : address × grid :=
  (finProdFinEquiv ((X i).1,(Y j).1),finProdFinEquiv ((X i).2,(Y j).2))

theorem distinct (X : leftMap) (Y : rightMap) {i j k l : Fin d}
    (h : locate X Y i j = locate X Y k l) : i = k ∧ j = l := by
  have h₁ := finProdFinEquiv.injective (congrArg Prod.fst h)
  have h₂ := finProdFinEquiv.injective (congrArg Prod.snd h)
  simp only [Prod.mk.injEq] at h₁ h₂
  exact ⟨X.injective (Prod.ext h₁.1 h₂.1),Y.injective (Prod.ext h₁.2 h₂.2)⟩

def placement (X : leftMap) (Y : rightMap) : slots where
  toFun v := locate X Y (Half.pair v).1 (Half.pair v).2
  inj' := by
    intro u v
    obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
    obtain ⟨k,l,hkl,rfl⟩ := Triangle.covers v
    simp only [Half.pair_rank]
    intro h
    obtain ⟨rfl,rfl⟩ := distinct X Y h
    rfl

theorem at_rank (X : leftMap) (Y : rightMap) (i j : Fin d) (h : i < j) :
    placement X Y (Triangle.rank i j h) = locate X Y i j := by
  change locate X Y (Half.pair (Triangle.rank i j h)).1 (Half.pair (Triangle.rank i j h)).2 = _
  rw [Half.pair_rank]

noncomputable def block (X : leftMap) (s : Bits d) (u : Fin r) (i : Fin a) : Bool :=
  Function.extend X s (fun _ ↦ false) (u,i)

theorem get (X : leftMap) (s : Bits d) (i : Fin d) :
    block X s (X i).1 (X i).2 = s i :=
  X.injective.extend_apply s (fun _ ↦ false) i

noncomputable def tag (q : ℕ) (z : P) (X : leftMap) (Y : rightMap)
    (s : Bits d) (u : address) : ZMod q :=
  tile q z (block X s (finProdFinEquiv.symm u).1)
    (block Y s (finProdFinEquiv.symm u).2)

omit [NeZero q] [NeZero p] in
theorem row (z : P) (X : leftMap) (Y : rightMap) (s : Bits d) (u : Fin r) (v : Fin c) :
    tag q z X Y s (finProdFinEquiv (u,v)) =
      ↑z.val * ↑(scatter p b (block X s u)) * ↑(scatter p 1 (block Y s v)) := by
  simp only [tag,Equiv.symm_apply_apply,tile]

omit [NeZero q] in
theorem valid (h : p^(a*b) ∣ q) (t : ℕ) (X : leftMap) (Y : rightMap) :
    Matches p t (placement X Y) (tag q (-(2^t) : P) X Y) := by
  intro s
  funext u
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers u
  simp only [WordPacking.select,at_rank,locate,tag,Equiv.symm_apply_apply,lookup h,get,
    Triangle.signal_rank]
  cases hi : s i <;> cases hj : s j <;> simp [binaryEmbed,hi,hj]

end

end FormalProof4FHE.LWE.GSWOneCircular.OuterPacking

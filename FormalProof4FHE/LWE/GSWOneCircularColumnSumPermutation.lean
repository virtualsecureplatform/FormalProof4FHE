import FormalProof4FHE.LWE.GSWOneCircularInPlaceTestSecurity

/-! # A common triangular-table reader using the sum of all columns -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ColumnSum
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FirstMask (draw)
open TriangleCenter (yes)

open SampleMix (offset addition coins)

open SharedColumn (Compatible perm)

/-! ## A single transformation using the sum of the columns -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool

def total (x : Ys) := ∑ j, x j

theorem good {v : R} (hv : Compatible v) (m : Ys) : IsUnit (1+total (v • m)) := by
  simp only [total,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum]
  exact hv _

def row (m z x : Ys) := x + offset m z (total x)

def masks (m : Ys) (A : As) : As :=
  A + Matrix.of (fun i j ↦ m j * (∑ a, A i a))

def send (m z : Ys) (X : Tr) : Tr :=
  X + addition m z (fun i ↦ ∑ j, X.1 i j) (total X.2)

theorem sum_row (m z x : Ys) :
    total (x + offset m z (total x)) = (1+total m) * total x + total z := by
  simp only [total,Pi.add_apply,offset,Finset.sum_add_distrib,Finset.sum_mul,add_mul,one_mul]
  abel

theorem row_injective {m : Ys} (hm : IsUnit (1 + total m)) (z : Ys) :
    Function.Injective (row m z) := by
  intro x y h
  have hh := congrArg total h
  rw [row,row,sum_row,sum_row] at hh
  have hc : total x = total y :=
    hm.mul_left_cancel (add_right_cancel hh)
  unfold row at h
  rw [hc] at h
  exact add_right_cancel h

theorem masks_injective {m : Ys} (hm : IsUnit (1 + total m)) :
    Function.Injective (masks m) := by
  intro A B h
  ext i j
  have hh : row m 0 (fun a ↦ A i a) = row m 0 (fun a ↦ B i a) := by
    funext a
    simpa only [row,total,offset,Pi.add_apply,Pi.zero_apply,add_zero,masks,Matrix.add_apply,
      Matrix.of_apply] using congrArg (fun X : As ↦ X i a) h
  exact congrFun (row_injective hm 0 hh) j

theorem injective {m : Ys} (hm : IsUnit (1 + total m)) (z : Ys) :
    Function.Injective (send m z) := by
  intro X Y h
  exact Prod.ext (masks_injective hm (congrArg Prod.fst h))
    (row_injective hm z (congrArg Prod.snd h))

theorem uniform {m : Ys} (hm : IsUnit (1 + total m)) (z : Ys) (F : Test) :
    score ($ᵗ Tr) (fun X ↦ F (send m z X)) = score ($ᵗ Tr) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (perm _ (injective hm z)) _ _ fun _ ↦ rfl

end

/-! ## The summed column changes the error by a scalar multiple of the total -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool

theorem on_draw (m z : Ys) (s : Ks) (e : Ys) (A : As) :
    send m z (draw s e A) = draw s (row m z e) (masks m A) := by
  unfold send
  have hy : total (draw s e A).2 = binaryEmbed s ⬝ᵥ (fun i ↦ ∑ j, A i j) + total e := by
    simp only [total,draw,Pi.add_apply,vecMul,dotProduct,Finset.sum_add_distrib,Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [hy,show (draw s e A).1 = A by rfl,TriangleShuffle.translate,SampleMix.phase]
  rfl

theorem fixed_score {m : Ys} (hm : IsUnit (1 + total m))
    (z : Ys) (s : Ks) (e : Ys) (F : Test) :
    score (SampleMix.fixed s e) (fun X ↦ F (send m z X)) =
      score (SampleMix.fixed s (row m z e)) F := by
  simp only [SampleMix.fixed,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (perm _ (masks_injective hm)) _ _ fun A ↦ ?_
  rw [on_draw]
  rfl

def reader (v : R) (S t : ℕ) (F : Test) : Test := fun X ↦ do
  let m ← coins k d S t
  let z ← coins k d S t
  F (send (v • m) (v • z) X)

def experiment (v : R) (S t : ℕ) (s : Ks) (e : Ys) (F : Test) : ProbComp Bool := do
  let m ← coins k d S t
  let z ← coins k d S t
  SampleMix.fixed s (row (v • m) (v • z) e) >>= F

theorem evaluate {v : R} (hv : Compatible v)
    (S t : ℕ) (s : Ks) (e : Ys) (F : Test) :
    score (SampleMix.fixed s e) (reader v S t F) = yes (experiment v S t s e F) := by
  unfold score reader
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event]
  unfold experiment yes
  rw [PartialSearch.event]
  refine congrArg (expectation _) (funext fun m ↦ ?_)
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext fun z ↦ fixed_score (m := v • m) (good hv m) (v • z) s e F)

theorem fair {v : R} (hv : Compatible v)
    (S t : ℕ) (F : Test) :
    score ($ᵗ Tr) (reader v S t F) = score ($ᵗ Tr) F := by
  unfold score reader
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun m ↦ ?_)).trans (expectation_const _ _)
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun z ↦ ?_)).trans (expectation_const _ _)
  exact uniform (m := v • m) (good hv m) (v • z) F

end

/-! ## Polynomial overhead for summing all columns in the same observation -/

section

variable {k d : ℕ}
local notation "q" => modulus k
local notation "R" => ZMod (modulus k)
local notation "w" => width k
local notation "n" => Nat.choose d 2
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool
local notation "T" => batch (modulus k) d (Nat.choose d 2) (width k)
local notation "price" => FirstMask.price d (Nat.choose d 2) (width k)

theorem circuit (m z : Ys) :
    BatchSize T w (send m z) ((n+2) * (scaleCost w + adder w)) := by
  have hq : q = 2^w := by unfold modulus; rfl
  have hr : BatchSize T w id 0 := input
  have hb : 0+(n*adder w+w*(2*adder w)+0+adder w)+adder w ≤
      (n+2) * (scaleCost w + adder w) := by
    unfold scaleCost
    nlinarith [Nat.zero_le (n*(w*(2*adder w)))]
  constructor
  · intro i j
    have ht := sum hq (fun a X ↦ (id X : Tr).1 i a) (hr.mask i) Finset.univ
    rw [Finset.card_univ,Fintype.card_fin,zero_add] at ht
    exact (plus hq (hr.mask i j) (times hq ht (m j))).budget (by omega)
  intro j
  have ht := sum hq (fun a X ↦ (id X : Tr).2 a) hr.body Finset.univ
  rw [Finset.card_univ,Fintype.card_fin,zero_add] at ht
  exact (plus hq (hr.body j) (plus hq (times hq ht (m j)) (constant (z j)))).budget hb

theorem read_size (v : R) (S t : ℕ) {a : ℕ} {F : Test} (h : Mixture T F a) :
    Mixture T (reader v S t F) ((n+2)*price+a) := by
  apply OrderRank.choose_size (coins k d S t)
  intro m
  apply OrderRank.choose_size (coins k d S t)
  intro z
  apply TableMoment.grow (NativeCoupled.compose _ (bundle (circuit (v • m) (v • z))) h)
  unfold FirstMask.price
  exact le_of_eq (by ring)

end

end FormalProof4FHE.LWE.GSWOneCircular.ColumnSum

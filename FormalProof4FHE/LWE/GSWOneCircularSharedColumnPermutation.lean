import FormalProof4FHE.LWE.GSWOneCircularSplitCenterVotes

/-! # Reusing an input column with an even multiplier -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.SharedColumn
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

/-! ## Mixing a column into its own table by invertible row operations -/

section

variable {k d : ℕ}
local notation "Col" => Fin (Nat.choose d 2)
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool

def row (c : Col) (m z x : Ys) := x + offset m z (x c)

def masks (c : Col) (m : Ys) (A : As) : As :=
  A + Matrix.of (fun i j ↦ m j * A i c)

def send (c : Col) (m z : Ys) (X : Tr) : Tr :=
  X + addition m z (fun i ↦ X.1 i c) (X.2 c)

theorem row_injective (c : Col) {m : Ys} (hm : IsUnit (1 + m c)) (z : Ys) :
    Function.Injective (row c m z) := by
  intro x y h
  have hh := congrFun h c
  simp only [row,Pi.add_apply,offset,← add_assoc,add_left_inj] at hh
  have hc : x c = y c := hm.mul_left_cancel (by simpa only [add_mul,one_mul] using hh)
  unfold row at h
  rw [hc] at h
  exact add_right_cancel h

theorem masks_injective (c : Col) {m : Ys} (hm : IsUnit (1 + m c)) :
    Function.Injective (masks c m) := by
  intro A B h
  ext i j
  have hh : row c m 0 (fun a ↦ A i a) = row c m 0 (fun a ↦ B i a) := by
    funext a
    simpa only [row,offset,Pi.add_apply,Pi.zero_apply,add_zero,masks,Matrix.add_apply,
      Matrix.of_apply] using congrArg (fun X : As ↦ X i a) h
  exact congrFun (row_injective c hm 0 hh) j

theorem injective (c : Col) {m : Ys} (hm : IsUnit (1 + m c)) (z : Ys) :
    Function.Injective (send c m z) := by
  intro X Y h
  exact Prod.ext (masks_injective c hm (congrArg Prod.fst h))
    (row_injective c hm z (congrArg Prod.snd h))

noncomputable def perm {A : Type} [Finite A] (f : A → A) (h : Function.Injective f) : A ≃ A :=
  Equiv.ofBijective f ⟨h,Finite.surjective_of_injective h⟩

theorem uniform (c : Col) {m : Ys} (hm : IsUnit (1 + m c)) (z : Ys) (F : Test) :
    score ($ᵗ Tr) (fun X ↦ F (send c m z X)) = score ($ᵗ Tr) F := by
  simp only [score,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  exact Fintype.expect_equiv (perm _ (injective c hm z)) _ _ fun _ ↦ rfl

end

/-! ## The exact conditional law when one column is reused -/

section

variable {k d : ℕ}
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits d
local notation "Col" => Fin (Nat.choose d 2)
local notation "As" => Restriction.Masks (modulus k) d (Nat.choose d 2)
local notation "Ys" => Fin (Nat.choose d 2) → ZMod (modulus k)
local notation "Tr" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2)
local notation "Test" => BatchTranscript (ZMod (modulus k)) d (Nat.choose d 2) → ProbComp Bool

theorem on_draw (c : Col) (m z : Ys) (s : Ks) (e : Ys) (A : As) :
    send c m z (draw s e A) = draw s (row c m z e) (masks c m A) := by
  unfold send
  have hy : (draw s e A).2 c = binaryEmbed s ⬝ᵥ (fun i ↦ A i c) + e c := rfl
  rw [hy,show (draw s e A).1 = A by rfl,TriangleShuffle.translate,SampleMix.phase]
  rfl

theorem fixed_score (c : Col) {m : Ys} (hm : IsUnit (1 + m c))
    (z : Ys) (s : Ks) (e : Ys) (F : Test) :
    score (SampleMix.fixed s e) (fun X ↦ F (send c m z X)) =
      score (SampleMix.fixed s (row c m z e)) F := by
  simp only [SampleMix.fixed,score,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,LawfulMonad.pure_bind,
    PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  refine Fintype.expect_equiv (perm _ (masks_injective c hm)) _ _ fun A ↦ ?_
  rw [on_draw]
  rfl

def Compatible (v : R) := ∀ y, IsUnit (1+v*y)

theorem power {a : ℕ} (ha : 1 ≤ a) : Compatible ((2:R)^a) := by
  intro y
  rw [show a = a-1+1 by omega,pow_succ',mul_assoc]
  exact CleanSample.unit _

def reader (c : Col) (v : R) (S t : ℕ) (F : Test) : Test := fun X ↦ do
  let m ← coins k d S t
  let z ← coins k d S t
  F (send c (v • m) (v • z) X)

def experiment (c : Col) (v : R) (S t : ℕ) (s : Ks) (e : Ys) (F : Test) : ProbComp Bool := do
  let m ← coins k d S t
  let z ← coins k d S t
  SampleMix.fixed s (row c (v • m) (v • z) e) >>= F

theorem evaluate (c : Col) {v : R} (hv : Compatible v)
    (S t : ℕ) (s : Ks) (e : Ys) (F : Test) :
    score (SampleMix.fixed s e) (reader c v S t F) = yes (experiment c v S t s e F) := by
  unfold score reader
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event]
  unfold experiment yes
  rw [PartialSearch.event]
  refine congrArg (expectation _) (funext fun m ↦ ?_)
  rw [probOutput_bind_bind_swap]
  rw [PartialSearch.event,PartialSearch.event]
  exact congrArg (expectation _) (funext fun z ↦ fixed_score c (m := v • m) (hv _) (v • z) s e F)

theorem fair (c : Col) {v : R} (hv : Compatible v)
    (S t : ℕ) (F : Test) :
    score ($ᵗ Tr) (reader c v S t F) = score ($ᵗ Tr) F := by
  unfold score reader
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun m ↦ ?_)).trans (expectation_const _ _)
  rw [probOutput_bind_bind_swap,PartialSearch.event]
  refine (congrArg (expectation _) (funext fun z ↦ ?_)).trans (expectation_const _ _)
  exact uniform c (m := v • m) (hv _) (v • z) F

end

end FormalProof4FHE.LWE.GSWOneCircular.SharedColumn

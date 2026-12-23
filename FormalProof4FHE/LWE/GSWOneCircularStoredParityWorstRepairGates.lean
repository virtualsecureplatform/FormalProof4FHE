import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverPivot
import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstSelection

/-! # Boolean gate bounds for the signed pivot reconstruction -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open IntervalCover.Circuit.Gates.Decode (unpack)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open GSWBinaryRandomization (transformTranscript)
open Correction.Affine (Secret Body)
open scoped Classical


open Correction.Affine.Rigidity.Public.Rows.Projection
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open IntervalCover.Circuit.Gates.Elimination
open LeftoverHash

variable {X : Type} {S : Signals X} {q w r d a : ℕ} [NeZero q]

def inverseCost (r d w : ℕ) :=
  ((r+r)*d)*w*(0+scaleCost w) + computeCost d (r+r) w

theorem inverse_gates (hq : q = 2^w) (hw : 0 < w) (H : X → Seed q r d)
    (hh : ∀ i j, Has S w (fun x ↦ H x i j) 0) (i : Fin (r+r)) (j : Fin d) :
    Has S w (fun x ↦ Tensor.Frame.Pivot.compute (Recycle.rows (Lift.signed (H x))) d i j)
      (inverseCost r d w) := by
  let F := fun (t : Fin (r+r) × Fin d) (x : X) ↦ Lift.signed (H x) t.1 t.2
  have hf (t) : Has S w (F t) (0+scaleCost w) := by
    obtain ⟨u,v⟩ := t
    refine Fin.addCases ?_ ?_ u
    · intro l
      simp only [F,Lift.signed,Fin.addCases_left]
      exact (hh l v).budget (Nat.zero_le _)
    intro l
    simp only [F,Lift.signed,Fin.addCases_right,Pi.neg_apply]
    exact negate hq (hh l v)
  have hs := collect hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hs
  exact hs.series (compute_size hq hw (fun x ↦ Recycle.rows (Lift.signed (H x)))
    (fun u v ↦ IntervalCover.Circuit.Gates.Elimination.read (f := F) (v,u)) i j)

def liftCost (r d w a : ℕ) :=
  let m := dotCost d w (inverseCost r d w) a
  m + (m + scaleCost w) + adder w

theorem lift_gates (hq : q = 2^w) (hw : 0 < w) (H : X → Seed q r d)
    (hh : ∀ i j, Has S w (fun x ↦ H x i j) 0) (y : X → Vec q d)
    (hy : ∀ i, Has S w (fun x ↦ y x i) a) (i : Fin r) :
    Has S w (fun x ↦ Lift.liftVector (H x) (y x) i) (liftCost r d w a) := by
  have hm (l : Fin (r+r)) := dot hq (inverse_gates hq hw H hh l) hy
  simp only [Lift.liftVector,sub_eq_add_neg]
  exact plus hq (hm (Fin.castAdd r i)) (negate hq (hm (Fin.natAdd r i)))

open Correction.Affine.Rigidity.Public.Rows (rows index Coords)
variable (k : ℕ)
local notation "W" => width k
local notation "D" => depth k
local notation "R" => rows k

def repairCost (r d w a : ℕ) :=
  a + liftCost r d w (0 + (dotCost r w a 0 + scaleCost w) + adder w) + adder w

theorem line_gates (H : X → HSeed k) (y : X → Reduced k) (v : X → Body k)
    (hh : ∀ i j, Has S W (fun x ↦ H x i j) 0)
    (hy : ∀ i, Has S W (fun x ↦ y x i) 0)
    (hv : ∀ i, Has S W (fun x ↦ v x i) a) (i : Fin (count k)) :
    Has S W (fun x ↦ v x i + Lift.extend k (H x)
      (y x - compress (index k) (H x) (v x)) i) (repairCost R D W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have hw : 0 < W := by unfold width scale; positivity
  let z := fun x ↦ y x - compress (index k) (H x) (v x)
  have hz (j) : Has S W (fun x ↦ z x j)
      (0 + (dotCost R W a 0 + scaleCost W) + adder W) := by
    simp only [z,sub_eq_add_neg]
    exact plus hq (hy j) (negate hq (dot hq (fun l ↦ hv (index k l)) (fun l ↦ hh l j)))
  apply plus hq (hv i)
  by_cases hi : i.val < R
  · simp only [Lift.extend,dite_eq_left hi]
    exact lift_gates hq hw H hh z hz ⟨i.val,hi⟩
  simp only [Lift.extend,dite_eq_right hi]
  exact (constant _).budget (Nat.zero_le _)

def matrixWires : Signals (Columns k) :=
  state W (fun t : Coords k × Fin D ↦ fun C : Columns k ↦ C t.1 t.2)

theorem entry (i : Coords k) (j : Fin D) :
    Has (matrixWires k) W (fun C ↦ C i j) 0 := by
  apply Builds.wires
  rintro _ ⟨u,rfl⟩
  exact ⟨((i,j),u),rfl⟩

theorem rebuild_gates (F : Columns k → Batch k)
    (hf : BatchSize (matrixWires k) W F a) :
    BatchSize (matrixWires k) W
      (fun C ↦ Lift.rebuild k (Lift.sections k) C (F C)) (repairCost R D W a) := by
  have hh (i j) : Has (matrixWires k) W (fun C ↦ seedOf k C i j) 0 :=
    entry k (.inr (.inr i)) j
  constructor
  · intro i j
    exact line_gates k (seedOf k) (fun C ↦ C (.inr (.inl i))) (fun C ↦ (F C).1 i)
      hh (entry k _) (hf.mask i) j
  intro j
  exact line_gates k (seedOf k) (fun C ↦ C (.inl ())) (fun C ↦ (F C).2)
    hh (entry k _) hf.body j

theorem finish_gates (F : Columns k → Batch k)
    (hf : BatchSize (matrixWires k) W F a) :
    Builds (matrixWires k) (pull (fun C ↦ finish k C (F C)) (StoredParity.Circuit.wires k))
      ((dimension k+1)*count k*W*repairCost R D W a) := by
  unfold StoredParity.Circuit.wires stored pull finish
  rw [Set.image_image]
  simp only [Function.comp_def,readView_storeTranscript]
  exact bundle (rebuild_gates k F hf)

noncomputable def repairPoly (A : Polynomial ℕ) :=
  let n := (Polynomial.X+1)^2
  let w := n
  let m := rowPolynomial
  let r := m+m
  let u := w*(4*w+2)
  let v := w*(2*u)
  let mul := fun a b ↦ w*(w*(a+(b+v)+1)+u)
  let rem := fun d ↦ 0+(d*(mul 0 0+u)+v)+u
  let c := n*(mul (rem r) 0+u)
  let inv := w*(1*w*(0+mul (0+(c+v)+u) 0+u))
  let b := mul (mul (rem n) inv) (rem r)
  let sel := r*(w*(c+r*(c+1+1)+1+b+1)+u)
  let g := (r*n)*w*(0+v) + n*(r*n*w*(0+sel+u))
  let y := 0+(m*(mul A 0+u)+v)+u
  let t := n*(mul g y+u)
  (size+1)*m*w*(A + (t+(t+v)+u) + u)

set_option maxHeartbeats 1200000 in
theorem repair_eval (A : Polynomial ℕ) :
    (dimension k+1)*count k*W*repairCost R D W (A.eval k) ≤ (repairPoly A).eval k := by
  have hr : R ≤ count k := by
    simpa using Fintype.card_le_of_embedding (index k)
  have he : (repairPoly A).eval k =
      (dimension k+1)*count k*W*repairCost (count k) D W (A.eval k) := by
    simp only [repairPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
      Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_zero,
      size_eq,rowPolynomial_eval]
    rfl
  rw [he]
  unfold repairCost liftCost inverseCost computeCost stepCost
    IntervalCover.Circuit.Gates.Plan.selectCost changeCost invCost rowCost remCost dotCost
    IntervalCover.Circuit.Gates.Correction.mulCost
  dsimp only
  gcongr

theorem recovered_gates (A B : Polynomial ℕ) (F : Columns k → Batch k)
    (hf : BatchSize (matrixWires k) W F (A.eval k))
    (f : Guess k) (h : Fits k f (B.eval k)) (i : Fin (dimension k)) :
    Builds (matrixWires k) {fun C ↦ f (finish k C (F C)) i} ((repairPoly A+B).eval k) := by
  have ht := (h i).subst (fun C ↦ finish k C (F C))
  unfold pull at ht
  rw [Set.image_singleton] at ht
  rw [Polynomial.eval_add]
  exact ((finish_gates k F hf).budget (repair_eval k A)).series ht

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst

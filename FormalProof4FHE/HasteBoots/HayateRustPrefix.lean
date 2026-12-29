module
public import FormalProof4FHE.HasteBoots.HayateRustGreater

@[expose] public section
/-!
# The first factor and final sum in protocol 17

Each prefix starts at the transformed public accumulator. Each authenticated
round contributes only to later rows. The final sum instead uses the same
logical column in coefficient order.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPrefix

open HayateAtomic (F V)
open HayateMatrix (Point Table Certificate)
open HayateAffine (Expr literal transform)
open HayatePackedSource (Cells position compile)
open HayatePackedOrder (rounds halves small large)
open HayateRustFactor (Placed value compiled variable_value transformed main_part raw main_lane)
open HayateRustFactorTables (coefficient target_full)
open HayateLocations (count)
open HayateGate (Padded start)
open HayateTransform (Index Pair Word ntt)
open HayateGeometry (Rotation duplicated)
open HayateGeometryAddresses (product_at)
open HayatePackedBlindKey (part)
open HayateReadRows (Plan)
open WhirBatchFold (Bank)
open MatrixFold (Cube)
open PackedSumcheckSubclaim (Query)
open FlatMatrixFold (index)
open AccumulatorPackedQueries (whole coordinate correction whole_fold fold_add)
open HayateRustCyclic (edge packed initValue Half constant folded_end init_sub read_round)
open HayateRustGreater (points prior_fold total total_fold)
open HayateRustDigit (folding)
open HayateDeferredLayout (Source)
open HayateDeferredStages (stages Valid)
open HayateGeometryPlans (maps)
open HayateRustLanes (Served)
open HayateRustCertificate (FromOpening certificate)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 69000
set_option maxRecDepth 21000

variable {k : ℕ}
abbrev r (k : ℕ) := count .prefixed k
abbrev Input (k : ℕ) := Bank F (r k)
def coefficients (g : Fin k) : Cells (r k) 18 18 :=
  rounds fun b j => HayateMainMap.value .prefixed g j b
def deltas (g : Fin k) := HayatePackedRotation.target .prefixed g
def left (g : Fin k) (st : GoldPbsInstance) : Cells (r k) 18 18 :=
  rounds fun b j => transform (HayatePrefixProduct.prior g st j b)
def initial (st : GoldPbsInstance) (c : Point 7) (q : Point 10) (h : Half) : V :=
  h false *ᵥ q.fold (fun _ => c.fold (packed (fun b => ntt (start st b)) false)) +
  h true *ᵥ q.fold (fun _ => c.fold (packed (fun b => ntt (start st b)) true))

variable (g : Fin k) (st : GoldPbsInstance) (a : Input k) (c : Point 7) (q : Point 10) (h : Half)
def data (b : Bool) (j : Cube 10) : Word :=
  fun i => value 18 a (HayateMainMap.value .prefixed g (index 10 j) b i)

theorem prefix_word (b : Bool) (j : Cube 10) :
    ntt (fun i => value 18 a (HayatePrefixProduct.prior g st (index 10 j) b i)) =
    ntt (start st b) +
      ∑ l : Cube 10, if (index 10 l).val < (index 10 j).val then ntt (data g a b l) else 0 := by
  have eq : (fun i => value 18 a (HayatePrefixProduct.prior g st (index 10 j) b i)) =
      start st b + ∑ l : Cube 10, if (index 10 l).val < (index 10 j).val then data g a b l else 0 := by
    funext i
    simp only [HayatePrefixProduct.prior,map_sum,map_add,constant,Pi.add_apply,Finset.sum_apply]
    apply congrArg (start st b i + ·)
    refine Eq.trans (Equiv.sum_comp (index 10) _).symm ?_
    apply Finset.sum_congr rfl
    intro l _
    split
    · rfl
    rw [map_zero];rfl
  rw [eq,map_add,map_sum]
  apply congrArg (ntt (start st b) + ·)
  apply Finset.sum_congr rfl
  intro l _
  split
  · rfl
  exact map_zero ntt

theorem prefix_slice (b : Bool) (j : Cube 10) :
    (fun x => (compile (left g st)).table a (coordinate x j b)) =
    packed (fun b => ntt (start st b)) b +
      ∑ l : Cube 10, if (index 10 l).val < (index 10 j).val then
        (fun x => (compile (deltas g)).table a (coordinate x l b)) else 0 := by
  funext x i
  rw [left,read_round,transformed,prefix_word]
  simp only [Finset.sum_apply,Pi.add_apply,packed]
  apply congrArg (ntt (start st b) (position x i) + ·)
  apply Finset.sum_congr rfl
  intro l _
  split
  · simp only [deltas,HayatePackedRotation.target,read_round,transformed];rfl
  rfl
theorem prefix_evaluated (b : Bool) (j : Cube 10) :
    c.fold (fun x => (compile (left g st)).table a (coordinate x j b)) =
    c.fold (packed (fun b => ntt (start st b)) b) +
      HayateRustGreater.prior (fun l =>
        c.fold (fun x => (compile (deltas g)).table a (coordinate x l b))) j := by
  rw [prefix_slice]
  change folding c _ = folding c _ + _
  rw [map_add,map_sum]
  apply congrArg (c.fold (packed (fun b => ntt (start st b)) b) + ·)
  apply Finset.sum_congr rfl
  intro l _
  split
  · rfl
  exact map_zero (folding c)

theorem prefix_fold :
    (whole c q h).fold ((compile (left g st)).table a) = initial st c q h +
    ((points c q h).map (fun p => p.fold ((compile (deltas g)).table a))).sum := by
  rw [whole_fold,prior_fold,initial]
  simp only [prefix_evaluated,fold_add,Matrix.mulVec_add]
  abel
def sumValue : Pair :=
  fun b i => ∑ j : Padded, value 18 a (HayateMainMap.value .prefixed g j b i)

theorem total_half (b : Bool) :
    (total 10).fold (fun j =>
      c.fold (fun x => (compile (coefficients g)).table a (coordinate x j b))) =
    c.fold (packed (sumValue g a) b) := by
  rw [total_fold]
  have eq : (∑ j : Cube 10, fun x =>
      (compile (coefficients g)).table a (coordinate x j b)) = packed (sumValue g a) b := by
    funext x i
    simp only [Finset.sum_apply,coefficients,read_round,packed,sumValue]
    exact Equiv.sum_comp (index 10)
      (fun j => value 18 a (HayateMainMap.value .prefixed g j b (position x i)))
  rw [← eq]
  exact (map_sum (folding c) _ _).symm

theorem total_query :
    (whole c (total 10) h).fold ((compile (coefficients g)).table a) =
    initValue c h (sumValue g a) := by
  rw [whole_fold,total_half,total_half]
  simp only [initValue,correction,Matrix.one_mulVec]

theorem finish_fold (acc : Pair) :
    (edge c h).fold ((HayatePrefixProduct.finish g st acc).table a) =
    (whole c (total 10) h).fold ((compile (coefficients g)).table a) -
      initValue c h (acc - start st) := by
  rw [HayatePrefixProduct.finish,folded_end,total_query]
  simp only [map_sub,map_sum,constant]
  exact init_sub c h (sumValue g a) (acc-start st)

variable {p : Plan (r k)} {u : Source p} {ok : Valid u true}

theorem placed_coeff (shape : Rotation .prefixed k p) :
    Placed p .prefixed k false (19*g.val+16) (coefficients g) := by
  intro a b j i
  have single : ¬duplicated .prefixed k (19*g.val+16) := target_full g
  rw [decide_eq_false single,HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    refine ⟨_,product_at shape g b (part j cut),?_⟩
    simp only [coefficients,HayatePackedOrder.row,HayateMainMap.value,cut,
      ↓reduceDIte,variable_value,raw]
    rfl
  rw [ite_eq_right cut]
  simp only [coefficients,HayatePackedOrder.row,HayateMainMap.value,cut,↓reduceDIte,map_zero]
variable (shape : Rotation .prefixed k p) (layout : u.layout = some (maps .prefixed k p))

include shape layout in
theorem accumulated {pts : List (Point 18)} {answers : List V}
    (paid : List.Forall₂ (Served u ok true (19*g.val+16)) pts answers) (l : Fin 8) :
    FromOpening ((stages u ok).request 18) 18 (answers.sum l)
      (fun a => ((pts.map (fun x => x.fold ((compile (deltas g)).table a))).sum l)) := by
  induction paid with
  | nil =>
    simp only [List.sum_nil,List.map_nil]
    exact FromOpening.fixed _
  | @cons pt v ts vs given tail ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    exact (main_lane ok layout (HayateRustFactorTables.target shape g) given l).add ih

include shape layout in
theorem left_lane {answers : List V}
    (paid : List.Forall₂ (Served u ok true (19*g.val+16)) (points c q h) answers)
    (l : Fin 8) :
    FromOpening ((stages u ok).request 18) 18 ((initial st c q h + answers.sum) l)
      (fun a => (whole c q h).fold ((compile (left g st)).table a) l) := by
  apply ((FromOpening.fixed (initial st c q h l)).add (accumulated g shape layout paid l)).congr rfl
  intro x
  rw [prefix_fold]
  rfl

include shape layout in
theorem finish (acc : Pair)
    (paid : Served u ok false (19*g.val+16) (whole c (total 10) h)
      (initValue c h (acc - start st))) :
    Nonempty (Certificate (HayatePrefixProduct.finish g st acc)
      ((stages u ok).request 18) (edge c h) 0) := by
  apply certificate
  intro l
  apply ((main_lane ok layout (placed_coeff g shape) paid l).sub
    (.fixed (initValue c h (acc - start st) l))).congr
  · rw [sub_self];rfl
  intro x
  exact congrFun (finish_fold g st x c h acc).symm l
end
end FormalProof4FHE.HasteBoots.HayateRustPrefix

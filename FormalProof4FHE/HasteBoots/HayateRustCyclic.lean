module
public import FormalProof4FHE.HasteBoots.HayateRustFactorTables
public import FormalProof4FHE.HasteBoots.HayatePackedFused
public import FormalProof4FHE.HasteBoots.AccumulatorQuerySplit

@[expose] public section
/-!
# Fused accumulator queries and residuals

Rows 0 and 727 carry the endpoints. The eleven carry queries
implement a cyclic successor, with a correction for row 1023.
All equations below act on arbitrary physical tables.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustCyclic

open HayateAtomic (F V)
open HayateMatrix (Point Table Certificate)
open HayateAffine (Expr literal)
open HayatePackedSource (Cells position compile)
open HayatePackedOrder (rounds halves small large)
open HayatePackedColumns (state)
open HayatePackedContinuity (difference residual)
open HayateRustFactor (Placed value compiled variable_value)
open HayateRustFactorTables (coefficient)
open HayateLocations (count)
open HayateGate (Padded Round slot start)
open HayateTransform (Index Pair)
open HayateNative (accTrack)
open HayateGeometry (Rotation)
open HayateReadRows (Plan)
open WhirBatchFold (Bank)
open MatrixFold (Cube)
open PackedSumcheckSubclaim (Query)
open FlatMatrixFold (index)
open AccumulatorPackedQueries (append whole coordinate shiftWhole correction impulse)
open AccumulatorShiftQueries (successor selected weight)
open Protocol13NoPowSecurity (GoldPbsInstance)
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 280000
set_option maxRecDepth 22000

variable {r n k : ℕ}
abbrev Mat := Matrix (Fin 8) (Fin 8) F
abbrev Half := Bool → Mat
abbrev AccBank (k : ℕ) := Bank F (count .fused k)
def row (j : Padded) : Cube 10 := (index 10).symm j
def wrap : Padded := ⟨1023,by decide⟩
def last : Padded := ⟨727,by decide⟩
def atRow (c : Point 7) (h : Half) (j : Padded) := whole c (selected (row j)) h
def edge (c : Point 7) (h : Half) : Point 8 := append c (.cons h .nil)
def packed (acc : Pair) (b : Bool) (c : Cube 7) : V := fun l => acc b (position c l)
def initValue (c : Point 7) (h : Half) (acc : Pair) := correction c h 1 (packed acc)
def adjust (c : Point 7) (q : Point 10) (h : Half) (j : Padded) (acc : Pair) :=
  correction c h (weight q (row j)) (packed acc)
theorem coordinate_full (c : Cube 7) (t : Cube 10) (b : Bool) (l : Fin 8) :
    position (coordinate c t b) l = large (b,index 10 t,position c l) := by
  apply Fin.ext
  rw [HayatePackedOrder.long]
  change 8 * (index ((1+10)+7) (coordinate c t b)).val + l.val = _
  rw [AccumulatorPackedQueries.coordinate_index]
  simp only [position,HayateLocations.side]
  cases b <;> simp <;> omega

theorem coordinate_end (c : Cube 7) (b : Bool) (l : Fin 8) :
    position (coordinate c (show Cube 0 from ()) b) l = small (b,position c l) := by
  apply Fin.ext
  rw [HayatePackedOrder.short]
  change 8 * (index ((1+0)+7) (coordinate c (show Cube 0 from ()) b)).val + l.val = _
  rw [AccumulatorPackedQueries.coordinate_index]
  have z : (index 0 ()).val = 0 := by have := (index 0 ()).isLt;omega
  simp only [z,position,HayateLocations.coordinate,HayateLocations.side]
  cases b <;> simp
  omega

theorem read_round (a : Bank F r) (f : Bool → Padded → Index → Expr r 18)
    (c : Cube 7) (t : Cube 10) (b : Bool) (l : Fin 8) :
    (compile (rounds f)).table a (coordinate c t b) l =
      value 18 a (f b (index 10 t) (position c l)) := by
  rw [compiled,coordinate_full,HayatePackedOrder.row]

theorem read_half (a : Bank F r) (f : Bool → Index → Expr r 18)
    (c : Cube 7) (b : Bool) (l : Fin 8) :
    (compile (halves f)).table a (coordinate c (show Cube 0 from ()) b) l =
      value 18 a (f b (position c l)) := by
  rw [compiled,coordinate_end,HayatePackedOrder.half]

theorem constant (a : Bank F r) (s : F) : value 18 a (literal s) = s := by
  simp [value,literal]

theorem successor_row (j : Cube 10) :
    index 10 (successor j) = HayatePackedContinuity.next (index 10 j) := by
  apply Fin.ext
  rw [AccumulatorShiftQueries.successor_index];rfl
def current (g : Fin k) : Cells (count .fused k) 18 18 :=
  rounds fun b j => state g j b

def differenceRow (g : Fin k) : Cells (count .fused k) 18 18 :=
  rounds fun b j => HayateMainMap.value .fused g j b

variable (g : Fin k) (st : GoldPbsInstance) (acc : Pair) (a : AccBank k)
    (c : Point 7) (q : Point 10) (h : Half)

def sectionAt (f : Cells r 18 18) (u : Bank F r) (j : Padded) (b : Bool)
    (bit : Cube 7) : V := (compile f).table u (coordinate bit (row j) b)

theorem selected_at (f : Cells r 18 18) (u : Bank F r) (j : Padded) :
    (atRow c h j).fold ((compile f).table u) =
      initValue c h (fun b i =>
        value 18 u (f (large (b,j,i)))) := by
  rw [atRow,AccumulatorPackedQueries.selectWhole_fold]
  have eq (b : Bool) :
      (fun bit => (compile f).table u (coordinate bit (row j) b)) =
      packed (fun b i => value 18 u (f (large (b,j,i)))) b := by
    funext bit lane
    rw [compiled,coordinate_full,row,Equiv.apply_symm_apply]
    rfl
  simp only [eq,initValue,correction,Matrix.one_mulVec]

theorem folded_end (f : Bool → Index → Expr r 18) (u : Bank F r) :
    (edge c h).fold ((compile (halves f)).table u) =
      initValue c h (fun b i => value 18 u (f b i)) := by
  change (whole c (.nil : Point 0) h).fold _ = _
  rw [AccumulatorPackedQueries.whole_fold]
  have eq (b : Bool) :
      (fun bit => (compile (halves f)).table u (coordinate bit (show Cube 0 from ()) b)) =
      packed (fun b i => value 18 u (f b i)) b := by
    funext bit lane
    exact read_half u f bit b lane
  change h false *ᵥ c.fold _ + h true *ᵥ c.fold _ = _
  simp only [eq,initValue,correction,Matrix.one_mulVec]

theorem init_add (x y : Pair) :
    initValue c h (fun b i => x b i + y b i) = initValue c h x + initValue c h y := by
  have eq (b : Bool) (z : Cube 7) :
      packed (fun b i => x b i + y b i) b z = packed x b z + packed y b z := rfl
  simp only [initValue,correction,Matrix.one_mulVec,funext (eq false),funext (eq true),
    AccumulatorPackedQueries.fold_add,Matrix.mulVec_add]
  abel

theorem init_sub (x y : Pair) :
    initValue c h (fun b i => x b i - y b i) = initValue c h x - initValue c h y := by
  have eq (b : Bool) (z : Cube 7) :
      packed (fun b i => x b i - y b i) b z = packed x b z - packed y b z := rfl
  simp only [initValue,correction,Matrix.one_mulVec,funext (eq false),funext (eq true),
    AccumulatorPackedQueries.fold_sub,Matrix.mulVec_sub]
  abel
theorem initial_fold :
    (edge c h).fold ((residual g st acc 0).table a) =
      (atRow c h 0).fold ((compile (current g)).table a) - initValue c h (start st) := by
  change (edge c h).fold ((compile (halves fun b i =>
    state g 0 b i - literal (start st b i))).table a) = _
  rw [folded_end,selected_at]
  simp only [map_sub,constant,current,HayatePackedOrder.row]
  exact init_sub _ _ _ _

theorem final_fold :
    (edge c h).fold ((residual g st acc 1).table a) =
      ((atRow c h last).fold ((compile (current g)).table a) +
       (atRow c h last).fold ((compile (differenceRow g)).table a)) - initValue c h acc := by
  change (edge c h).fold ((compile (halves fun b i =>
    HayatePackedContinuity.output g last b i - literal (acc b i))).table a) = _
  rw [folded_end,selected_at,selected_at]
  simp only [map_sub,map_add,constant,current,differenceRow,HayatePackedOrder.row,
    HayatePackedContinuity.output]
  rw [init_sub,init_add]

def following (g : Fin k) : Cells (count .fused k) 18 18 :=
  rounds fun b j => state g (HayatePackedContinuity.next j) b

def spike (j : Padded) (v : Pair) : Cells (count .fused k) 18 18 :=
  rounds fun b t i => if t.val = j.val then literal (v b i) else 0

theorem paid_spike (j : Padded) (v : Pair) :
    (whole c q h).fold ((compile (spike j v)).table a) = adjust c q h j v := by
  apply AccumulatorPackedQueries.whole_impulse c q h (row j) (packed v)
  intro bit t b
  funext l
  simp only [spike,read_round,impulse,row,Equiv.apply_symm_apply,← Fin.val_inj]
  split <;> simp [constant]
  rfl

theorem paid_shift :
    (whole c q h).fold ((compile (following g)).table a) =
    ((shiftWhole c q h).map (fun p => p.fold ((compile (current g)).table a))).sum := by
  rw [AccumulatorPackedQueries.whole_fold,AccumulatorPackedQueries.shiftWhole_fold]
  have eq (b : Bool) (bit : Cube 7) (t : Cube 10) :
      (compile (following g)).table a (coordinate bit t b) =
      (compile (current g)).table a (coordinate bit (successor t) b) := by
    funext l
    rw [following,current,read_round,read_round,successor_row]
  simp only [eq]
theorem difference_table :
    (compile (rounds (difference g st acc))).table a =
      fun z => (compile (following g)).table a z -
        ((compile (current g)).table a z + (compile (differenceRow g)).table a z) -
        ((compile (spike wrap (start st))).table a z - (compile (spike last acc)).table a z) := by
  funext z l
  simp only [compiled,Pi.sub_apply,Pi.add_apply,following,current,differenceRow,spike]
  obtain ⟨⟨b,j,i⟩,hz⟩ := large.surjective (position z l)
  rw [← hz]
  simp only [HayatePackedOrder.row,difference,HayatePackedContinuity.output,map_sub,map_add]
  rfl

theorem continuity_fold :
    (whole c q h).fold ((residual g st acc 2).table a) =
      (((shiftWhole c q h).map (fun p => p.fold ((compile (current g)).table a))).sum -
        ((whole c q h).fold ((compile (current g)).table a) +
         (whole c q h).fold ((compile (differenceRow g)).table a))) -
        (adjust c q h wrap (start st) - adjust c q h last acc) := by
  change (whole c q h).fold ((compile (rounds (difference g st acc))).table a) = _
  rw [difference_table,AccumulatorPackedQueries.fold_sub,
    AccumulatorPackedQueries.fold_sub,AccumulatorPackedQueries.fold_sub,
    AccumulatorPackedQueries.fold_add,paid_shift,paid_spike,paid_spike]
open HayateGeometry (duplicated stride)
open HayateGeometryAddresses (accumulator_at product_at productTable)
open HayatePackedBlindKey (part)
open HayateRustFactor (raw main_part transformed)
open HayateRustFactorTables (target_full main_width)

variable {p : Plan (count .fused k)}

theorem ordinary : ¬duplicated .fused k (20*g.val+17) := by
  simp only [duplicated,stride]
  split <;> omega

theorem placed_acc (shape : Rotation .fused k p) :
    Placed p .fused k false (20*g.val+17) (current g) := by
  intro a b j i
  rw [decide_eq_false (ordinary g),HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    refine ⟨_,accumulator_at g b (part j cut) shape,?_⟩
    simp only [current,HayatePackedOrder.row,state,cut,↓reduceDIte,variable_value,raw]
  rw [ite_eq_right cut]
  simp only [current,HayatePackedOrder.row,state,cut,↓reduceDIte,map_zero]

theorem placed_delta (shape : Rotation .fused k p) :
    Placed p .fused k false (20*g.val+16) (differenceRow g) := by
  intro a b j i
  have single : ¬duplicated .fused k (20*g.val+16) := target_full g
  rw [decide_eq_false single,HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    refine ⟨_,product_at shape g b (part j cut),?_⟩
    simp only [differenceRow,HayatePackedOrder.row,HayateMainMap.value,cut,
      ↓reduceDIte,variable_value,raw]
    rfl
  rw [ite_eq_right cut]
  simp only [differenceRow,HayatePackedOrder.row,HayateMainMap.value,cut,↓reduceDIte,map_zero]

theorem placed_ntt (shape : Rotation .fused k p) :
    Placed p .fused k true (20*g.val+17) (HayatePackedFused.left g) := by
  intro a b j i
  rw [decide_eq_false (ordinary g),HayateLocations.full]
  by_cases cut : j.val < 768
  · rw [ite_eq_left cut]
    refine ⟨_,accumulator_at g b (part j cut) shape,?_⟩
    simp only [HayatePackedFused.left,HayatePackedOrder.row,transformed,state,
      cut,↓reduceDIte,variable_value,main_part]
  rw [ite_eq_right cut]
  simp only [HayatePackedFused.left,HayatePackedOrder.row,transformed,state,
    cut,↓reduceDIte,map_zero]
  exact congrFun (map_zero HayateTransform.ntt) i
open HayateDeferredLayout (Source)
open HayateDeferredStages (stages Valid)
open HayateGeometryPlans (maps)
open HayateRustLanes (Served)
open HayateRustCertificate (FromOpening certificate)
open HayateRustFactor (main_lane)

variable {u : Source p} {ok : Valid u true}

structure Replies where
  base : V
  initial : V
  final : V
  shifts : List V
  out : V
  endOut : V

def statePoints : List (Point 18) :=
  whole c q h :: atRow c h 0 :: atRow c h last :: shiftWhole c q h

def products : List (Point 18) := [whole c q h,atRow c h last]

def states (r : Replies) := r.base :: r.initial :: r.final :: r.shifts
def deltas (r : Replies) := [r.out,r.endOut]

structure Supplied (ok : Valid u true) (r : Replies) : Prop where
  statesAt : List.Forall₂ (Served u ok false (20*g.val+17)) (statePoints c q h) (states r)
  valuesAt : List.Forall₂ (Served u ok false (20*g.val+16)) (products c q h) (deltas r)

structure Checked (r : Replies) : Prop where
  initial : r.initial = initValue c h (start st)
  final : r.final + r.endOut = initValue c h acc
  shift : r.shifts.sum - (r.base + r.out) = adjust c q h wrap (start st) - adjust c q h last acc

variable (shape : Rotation .fused k p) (layout : u.layout = some (maps .fused k p))

include shape layout in
theorem shifts {pts : List (Point 18)} {answers : List V}
    (paid : List.Forall₂ (Served u ok false (20*g.val+17)) pts answers) (l : Fin 8) :
    FromOpening ((stages u ok).request 18) 18 (answers.sum l)
      (fun a => ((pts.map (fun x => x.fold ((compile (current g)).table a))).sum l)) := by
  induction paid with
  | nil =>
    simp only [List.sum_nil,List.map_nil]
    exact FromOpening.fixed _
  | @cons pt v ts vs given tail ih =>
    simp only [List.map_cons,List.sum_cons,Pi.add_apply]
    exact (main_lane ok layout (placed_acc g shape) given l).add ih

include shape layout in
theorem endpoints {r : Replies} (src : Supplied g c q h ok r)
    (check : Checked st acc c q h r) :
    Nonempty (Certificate (residual g st acc 0) ((stages u ok).request 18) (edge c h) 0) ∧
    Nonempty (Certificate (residual g st acc 1) ((stages u ok).request 18) (edge c h) 0) ∧
    Nonempty (Certificate (residual g st acc 2) ((stages u ok).request 18) (whole c q h) 0) := by
  obtain ⟨ha,hd⟩ := src
  rw [statePoints,states] at ha
  rw [products,deltas] at hd
  obtain ⟨base,init,final,shift⟩ := (List.forall₂_cons.mp ha).imp_right
    (fun h => (List.forall₂_cons.mp h).imp_right List.forall₂_cons.mp)
  obtain ⟨input,out,_⟩ := (List.forall₂_cons.mp hd).imp_right List.forall₂_cons.mp
  refine ⟨certificate ?_,certificate ?_,certificate ?_⟩
  · intro l
    apply ((main_lane ok layout (placed_acc g shape) init l).sub
      (.fixed (initValue c h (start st) l))).congr
    · rw [check.initial,sub_self];rfl
    intro x
    exact congrFun (initial_fold g st acc x c h).symm l
  · intro l
    have sum := (main_lane ok layout (placed_acc g shape) final l).add
      (main_lane ok layout (placed_delta g shape) out l)
    apply (sum.sub (.fixed (initValue c h acc l))).congr
    · rw [← Pi.add_apply,check.final,sub_self];rfl
    intro x
    exact congrFun (final_fold g st acc x c h).symm l
  · intro l
    have sum := (main_lane ok layout (placed_acc g shape) base l).add
      (main_lane ok layout (placed_delta g shape) input l)
    apply (((shifts g shape layout shift l).sub sum).sub
      (.fixed ((adjust c q h wrap (start st) - adjust c q h last acc) l))).congr
    · rw [← Pi.add_apply,← Pi.sub_apply,check.shift,sub_self];rfl
    intro x
    exact congrFun (continuity_fold g st acc x c q h).symm l
open HayateEquality (Track)
open AccumulatorQuerySplit (parts)

def divided (x : Fin 18 → V) :=
  parts (c := 7) (r := 10) ((Track.full 18).query x)

theorem endpoints_query (x : Fin 18 → V) :
    Track.endpoints.query x = edge (divided x).1 (divided x).2.2 := rfl

theorem full_query (x : Fin 18 → V) :
    (Track.full 18).query x = whole (divided x).1 (divided x).2.1 (divided x).2.2 :=
  (AccumulatorQuerySplit.rebuild (c := 7) (r := 10) _).symm

include shape layout in
theorem linked (x : Fin 18 → V) {r : Replies}
    (src : Supplied g (divided x).1 (divided x).2.1 (divided x).2.2 ok r)
    (check : Checked st acc (divided x).1 (divided x).2.1 (divided x).2.2 r) :
    ∀ j, Nonempty (Certificate (residual g st acc j) ((stages u ok).request 18)
      ((accTrack j).query x) 0) := by
  obtain ⟨a,b,d⟩ := endpoints g st acc _ _ _ shape layout src check
  intro j
  fin_cases j
  · exact a
  · exact b
  · rw [← full_query] at d
    exact d
end
end FormalProof4FHE.HasteBoots.HayateRustCyclic

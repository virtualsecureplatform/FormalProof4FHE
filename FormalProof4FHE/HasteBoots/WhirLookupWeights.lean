module
public import FormalProof4FHE.HasteBoots.WhirMultiplicity

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirLookupWeights
open WhirGoldFour (K)
open WhirMultiplicity
noncomputable section

/-- Descend with the prefix product and unwind in reverse with its inverse. -/
def scan {F : Type} [Field F] [DecidableEq F] (acc : F) : List F → Option (F × List F)
  | [] => some (acc⁻¹, [])
  | x :: xs => if x = 0 then none else
    (scan (acc*x) xs).map fun (inv,out) => (inv*x,acc*inv :: out)

theorem scanned {F : Type} [Field F] [DecidableEq F] (xs : List F) (a : F) (ha : a ≠ 0) :
    scan a xs = if 0 ∈ xs then none else some (a⁻¹,xs.map Inv.inv) := by
  induction xs generalizing a with
  | nil => simp [scan]
  | cons x xs ih =>
    by_cases hx : x = 0
    · simp [scan,hx]
    rw [scan,ite_eq_right hx,ih _ (mul_ne_zero ha hx)]
    by_cases h : 0 ∈ xs
    · simp [h]
    simp [h,Ne.symm hx]
    constructor <;> field_simp

structure Item where
  pos : ℕ
  factor : K
  d : K

def scatter (w : ℕ → K) (x : Item × K) :=
  Function.update w x.1.pos (w x.1.pos + x.1.factor * x.2)

def contribution (j : ℕ) (x : Item) := if x.pos = j then x.factor * x.d⁻¹ else 0

theorem accumulated (xs : List Item) (w : ℕ → K) (j : ℕ) :
    (xs.zip (xs.map fun x => x.d⁻¹)).foldl scatter w j =
      w j + (xs.map (contribution j)).sum := by
  induction xs generalizing w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,ih,List.sum_cons]
    by_cases h : x.pos = j
    · subst j
      simp [scatter,contribution,add_assoc]
    simp [scatter,contribution,h,Ne.symm h]

variable (r : Registration)
def items := (List.ofFn fun g : Fin r.count =>
  List.ofFn fun t : Fin (r.groups g).rows =>
    Item.mk ((r.groups g).start+t.val) (r.delta ^ g.val) ((r.groups g).denom t)).flatten

open scoped Classical in
def build : Option (ℕ → K) :=
  (scan 1 ((items r).map Item.d)).map fun z =>
    ((items r).zip z.2).foldl scatter (fun _ => 0)

theorem total (j : Fin r.length) :
    ((items r).map (contribution j.val)).sum * r.delta = weight r j := by
  rw [← shifted,items,List.map_flatten,List.sum_flatten,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  congr 1
  apply Finset.sum_congr rfl
  intro g _
  simp only [Function.comp_apply,List.map_ofFn,List.sum_ofFn,contribution,column,
    Finset.mul_sum,mul_ite,mul_zero]

theorem has_zero : 0 ∈ (items r).map Item.d ↔ ∃ g t, (r.groups g).denom t = 0 := by
  constructor
  · intro h
    obtain ⟨x,hx,hz⟩ := List.mem_map.mp h
    obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp hl
    obtain ⟨t,rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨g,t,hz⟩
  · rintro ⟨g,t,h⟩
    exact List.mem_map.mpr ⟨_,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨g,rfl⟩,
      List.mem_ofFn.mpr ⟨t,rfl⟩⟩,h⟩

theorem rejected : build r = none ↔ ∃ g t, (r.groups g).denom t = 0 := by
  classical
  rw [← has_zero,build,scanned _ _ one_ne_zero]
  split <;> simp_all

theorem installed {w : ℕ → K} (ok : build r = some w) (stage : Fin 4) (j : Fin r.length) :
    w j.val * r.delta = vector r stage j.val := by
  classical
  have nz : 0 ∉ (items r).map Item.d := fun h => by
    have bad := (rejected r).mpr ((has_zero r).mp h)
    rw [ok] at bad
    contradiction
  rw [build,scanned _ _ one_ne_zero,ite_eq_right nz,Option.map_some,Option.some.injEq] at ok
  subst w
  rw [entry,← total,List.map_map]
  change ((items r).zip ((items r).map fun x => x.d⁻¹)).foldl scatter (fun _ => 0) j.val * _ = _
  rw [accumulated,zero_add]

open NativeFields
/-- Evaluate the row in column order, starting at the given power of y. -/
def row (y power acc : K) : List Goldilocks → K
  | [] => acc
  | v :: vs => row y (power*y) (acc + power * algebraMap Goldilocks K v) vs

theorem row_add (y power acc : K) (vs : List Goldilocks) :
    row y power acc vs = acc + row y power 0 vs := by
  induction vs generalizing power acc with
  | nil => simp [row]
  | cons v vs ih =>
    rw [row,row,zero_add,ih,add_assoc]
    rw [← ih (power*y) (power * algebraMap Goldilocks K v)]

structure Table (len : ℕ) where
  start : ℕ
  rows : ℕ
  fits : start + rows ≤ len
  data : Fin rows → List Goldilocks
  y : K

variable {len : ℕ} (table : Table len)
def group (z : K) : Group len :=
  ⟨table.start,table.rows,table.fits,fun i => row table.y 1 z (table.data i)⟩

open scoped Classical in
def accepts (z : K) : Bool :=
  decide (z ≠ 0 ∧ ∀ i, z + row table.y 1 0 (table.data i) ≠ 0)

theorem selected {draws : List K} {z : K} (h : draws.find? (accepts table) = some z) :
    z ≠ 0 ∧ ∀ i, (group table z).denom i ≠ 0 := by
  have ok := List.find?_some h
  unfold accepts at ok
  obtain ⟨ne,good⟩ := of_decide_eq_true ok
  refine ⟨ne,fun i => ?_⟩
  change row table.y 1 z (table.data i) ≠ 0
  rw [row_add]
  exact good i

theorem generated (tables : Fin r.count → Table r.length)
    (draws : Fin r.count → List K) (z : Fin r.count → K)
    (picked : ∀ g, (draws g).find? (accepts (tables g)) = some (z g))
    (registered : ∀ g, r.groups g = group (tables g) (z g)) :
    ∃ w, build r = some w ∧ ∀ stage (j : Fin r.length),
      w j.val * r.delta = vector r stage j.val := by
  cases h : build r with
  | some w => exact ⟨w,rfl,installed r h⟩
  | none =>
    obtain ⟨g,bad⟩ := (rejected r).mp h
    rw [registered g] at bad
    obtain ⟨i,zero⟩ := bad
    exact False.elim ((selected _ (picked g)).2 i zero)
end
end FormalProof4FHE.HasteBoots.WhirLookupWeights

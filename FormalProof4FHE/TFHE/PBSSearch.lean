module

public import FormalProof4FHE.TFHE.PBSTail

@[expose] public section

/-!
# Minimum key sizes for a fixed PBS profile

The address inequality depends only on switching and the output
inequality only on the gadget. Minimize each stored table independently.
The search covers every pair of positive counts and widths in the
arithmetic domain of `valid`. It makes no runtime optimality claim.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Search

/-- Recompute the allowance for each decomposition under consideration. -/
inductive Budget where
  | phase (u : Nat)
  | components (key cmux : Nat)
  | fft (precision : Nat) (conv : Conversion := .unit)

def floorCap (x : Rat) : Nat := x.num.toNat / x.den

def caps (p : Params) (d : Nat) (conv : Conversion := .unit) : Nat × Nat :=
  (floorCap (transformBound 1 1 d conv),
    floorCap (transformBound (2*p.levels) (maxDigit p) d conv))

def units (b : Budget) (p : Params) : Nat :=
  match b with
  | .phase u => u
  | .components k c => componentBudget p k c
  | .fft d conv => componentBudget p (caps p d conv).1 (caps p d conv).2

abbrev Shape := Nat × Nat

def configure (p : Params) (ks br : Shape) : Params :=
  { p with ksRows := ks.1, ksBits := ks.2, levels := br.1, bgBits := br.2 }

/-- Absolute-value table entries per switched coordinate. -/
def entries (ks : Shape) := ks.1 * halfStep ks.2

/-- Payload of the switching table and dense rank-one FFT key. The
latter stores 2*l rows of two polynomials of 1024 doubles per selector. -/
def keyBytes (p : Params) : Nat × Nat :=
  (switched p * entries (p.ksRows,p.ksBits) * (p.n+1) * ((p.lowBits+7)/8),
    p.n * (2*p.levels) * 2 * 1024 * 8)

def shapes (limit : Nat) : List Shape :=
  (List.range limit).flatMap fun i =>
    (List.range (limit / (i+1))).map (fun j => (i+1,j+1))

theorem mem_shapes {limit t k : Nat} :
    (t,k) ∈ shapes limit ↔ 0 < t ∧ 0 < k ∧ t*k ≤ limit := by
  constructor
  · intro h
    obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp h
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hi
    cases he
    rw [Nat.mul_comm]
    exact ⟨by omega, by omega, (Nat.le_div_iff_mul_le (by omega)).mp (List.mem_range.mp hj)⟩
  · rintro ⟨ht,hk,h⟩
    have ht' := Nat.le_trans (Nat.le_mul_of_pos_right t hk) h
    refine List.mem_flatMap.mpr ⟨t-1,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_map.mpr ⟨k-1,List.mem_range.mpr ?_,by simp [Nat.sub_add_cancel ht,
      Nat.sub_add_cancel hk]⟩
    rw [Nat.sub_add_cancel ht]
    have := (Nat.le_div_iff_mul_le ht).mpr (show k*t ≤ limit by rw [Nat.mul_comm]; exact h)
    omega

def switchOptions (p : Params) (bits : Nat) (goal : Goal := .sign) : List Shape :=
  (shapes p.lowBits).filter fun ks =>
    let q := { p with ksRows := ks.1, ksBits := ks.2 }
    decide (ks.2 < 32) && fits bits (goal.address (addressRadius q)) (addressProxy q)

def rotationOptions (p : Params) (bits : Nat) (b : Budget) (goal : Goal := .sign) : List Shape :=
  (shapes 31).filter fun br =>
    let q := { p with levels := br.1, bgBits := br.2 }
    goal.allowed && fits bits (goal.output (outputRadius q (units b q))) (outputProxy q)

def choose (p : Params) (bits : Nat) (b : Budget) (goal : Goal := .sign) : Option (Shape × Shape) := do
  let ks ← List.minOn? entries (switchOptions p bits goal)
  let br ← List.minOn? Prod.fst (rotationOptions p bits b goal)
  return (ks,br)

variable {p : Params} {goal : Goal} {bits : Nat} {b : Budget} {ks br : Shape}

theorem accepted_iff (hp : valid p = true) (hb : 0 < bits) :
    goal.check (configure p ks br) bits (units b (configure p ks br)) = true ↔
      ks ∈ switchOptions p bits goal ∧ br ∈ rotationOptions p bits b goal := by
  obtain ⟨t,k⟩ := ks
  obtain ⟨l,g⟩ := br
  have hu : units b (configure p (t,k) (l,g)) = units b { p with levels := l, bgBits := g } := by
    cases b <;> rfl
  rw [hu]
  simp only [Goal.check, Bool.and_eq_true, decide_eq_true_eq,
    switchOptions, rotationOptions, List.mem_filter, mem_shapes]
  constructor
  · rintro ⟨⟨⟨⟨hgok,hq⟩,_⟩,ha⟩,ho⟩
    unfold valid configure at hq
    obtain ⟨_,_,_,_,ht,hk,hk',htk,hl,hg,hlg,_⟩ := of_decide_eq_true hq
    exact ⟨⟨⟨ht,hk,htk⟩,hk',ha⟩,⟨hl,hg,Nat.le_of_lt_succ hlg⟩,hgok,ho⟩
  · rintro ⟨⟨⟨ht,hk,htk⟩,hk',ha⟩,⟨hl,hg,hlg⟩,hgok,ho⟩
    unfold valid at hp
    obtain ⟨a,c,d,e,_,_,_,_,_,_,_,rest⟩ := of_decide_eq_true hp
    refine ⟨⟨⟨⟨hgok,?_⟩,hb⟩,ha⟩,ho⟩
    exact decide_eq_true ⟨a,c,d,e,ht,hk,hk',htk,hl,hg,Nat.lt_succ_of_le hlg,rest⟩

private theorem min_le {xs : List Shape} {x y : Shape} {f : Shape → Nat}
    (h : List.minOn? f xs = some x) (hy : y ∈ xs) : f x ≤ f y := by
  have h' := List.apply_get_minOn?_le_of_mem (f := f) hy
  rwa [Option.get_of_eq_some _ h] at h'

theorem choose_iff :
    choose p bits b goal = some (ks,br) ↔
      List.minOn? entries (switchOptions p bits goal) = some ks ∧
      List.minOn? Prod.fst (rotationOptions p bits b goal) = some br := by
  simp [choose, Option.bind_eq_some_iff]

theorem accepted (hp : valid p = true) (hb : 0 < bits)
    (h : choose p bits b goal = some (ks,br)) :
    goal.check (configure p ks br) bits (units b (configure p ks br)) = true := by
  obtain ⟨a,c⟩ := choose_iff.mp h
  exact (accepted_iff hp hb).mpr ⟨List.minOn?_mem a, List.minOn?_mem c⟩

theorem complete (hp : valid p = true) (hb : 0 < bits)
    (h : goal.check (configure p ks br) bits (units b (configure p ks br)) = true) :
    (choose p bits b goal).isSome := by
  obtain ⟨a,c⟩ := (accepted_iff hp hb).mp h
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := entries) a)
  obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (List.isSome_minOn?_of_mem (f := Prod.fst) c)
  exact Option.isSome_iff_exists.mpr ⟨(x,y), choose_iff.mpr ⟨hx,hy⟩⟩

theorem minimal (hp : valid p = true) (hb : 0 < bits)
    (h : choose p bits b goal = some (ks,br)) (x y : Shape)
    (ok : goal.check (configure p x y) bits (units b (configure p x y)) = true) :
    entries ks ≤ entries x ∧ br.1 ≤ y.1 := by
  obtain ⟨a,c⟩ := choose_iff.mp h
  obtain ⟨ha,hc⟩ := (accepted_iff hp hb).mp ok
  exact ⟨min_le a ha, min_le c hc⟩

theorem smallest (hp : valid p = true) (hb : 0 < bits)
    (h : choose p bits b goal = some (ks,br)) (x y : Shape)
    (ok : goal.check (configure p x y) bits (units b (configure p x y)) = true) :
    let a := keyBytes (configure p ks br)
    let c := keyBytes (configure p x y)
    a.1 ≤ c.1 ∧ a.2 ≤ c.2 := by
  obtain ⟨hk,hl⟩ := minimal hp hb h x y ok
  constructor
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (switched p) hk))
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left p.n (Nat.mul_le_mul_left 2 hl))))

end FormalProof4FHE.TFHE.PBSCheck.Tail.Search

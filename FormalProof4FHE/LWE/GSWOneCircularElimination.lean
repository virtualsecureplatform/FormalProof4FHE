import FormalProof4FHE.LWE.GSWOneCircularSecurity

/-! # Public elimination of binary key prefixes

Each row is labelled by a partial assignment. A hidden linear functional
can single out the correct label. Column elimination retains every label
that can be singled out, without querying the functional. -/

open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Elimination

abbrev Bit := ZMod 2
abbrev Row (ι α : Type) := α × (ι → Bit)

variable {width : ℕ} {α : Type}

/-- Materialize each vector once to prevent repeated evaluation of the
previous round at every coordinate of a linear combination. -/
def freeze (x : Fin width → Bit) : Vector Bit width := Vector.ofFn x

@[simp] theorem freeze_eq (x : Fin width → Bit) : (freeze x).get = x := by
  funext i
  simp [freeze]

def kill (i : Fin width) (pivot : Fin width → Bit) (row : Row (Fin width) α) : Row (Fin width) α :=
  (row.1, (freeze (row.2 - row.2 i • pivot)).get)

/-- At most one retained label per column. Each step keeps the array
length fixed, even when duplicate rows or zero rows occur. -/
def trim : List (Fin width) → List (Row (Fin width) α) → List α
  | [], _ => []
  | i :: is, rows =>
    match rows.find? (fun x ↦ x.2 i = 1) with
    | none => trim is rows
    | some pivot => pivot.1 :: trim is (rows.map (kill i pivot.2))

theorem trim_length (cols : List (Fin width)) (rows : List (Row (Fin width) α)) :
    (trim cols rows).length ≤ cols.length := by
  induction cols generalizing rows with
  | nil => simp [trim]
  | cons i is ih =>
    rw [trim]
    split
    · exact (ih _).trans (Nat.le_succ _)
    · exact Nat.succ_le_succ (ih _)

theorem trim_keeps (cols : List (Fin width)) (rows : List (Row (Fin width) α))
    (f : (Fin width → Bit) →ₗ[Bit] Bit) (label : α)
    (hz : ∀ x ∈ rows, ∀ i, i ∉ cols → x.2 i = 0)
    (hw : ∃ x ∈ rows, f x.2 ≠ 0)
    (hs : ∀ x ∈ rows, f x.2 ≠ 0 → x.1 = label) :
    label ∈ trim cols rows := by
  induction cols generalizing rows with
  | nil =>
    obtain ⟨x, hx, hn⟩ := hw
    have he : x.2 = 0 := funext fun i ↦ hz x hx i (by simp)
    exact (hn (by rw [he, map_zero])).elim
  | cons i is ih =>
    rw [trim]
    cases h : rows.find? (fun x ↦ decide (x.2 i = 1)) with
    | none =>
      apply ih rows _ hw hs
      intro x hx j hj
      by_cases he : j = i
      · subst j
        have hne : x.2 i ≠ 1 := by simpa using List.find?_eq_none.mp h x hx
        exact (by decide : ∀ b : Bit, b ≠ 1 → b = 0) _ hne
      · exact hz x hx j (by simp [hj, he])
    | some pivot =>
      have hp := List.mem_of_find?_eq_some h
      have ho : pivot.2 i = 1 := by simpa using List.find?_some h
      rw [List.mem_cons]
      by_cases hn : f pivot.2 = 0
      · right
        apply ih
        · intro y hy j hj
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          by_cases he : j = i
          · subst j
            simp [kill, ho]
          · have hh : j ∉ i :: is := by simp [hj, he]
            simp [kill, hz x hx j hh, hz pivot hp j hh]
        · obtain ⟨x, hx, hf⟩ := hw
          exact ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, by simpa [kill, hn] using hf⟩
        · intro y hy hf
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          exact hs x hx (by simpa [kill, hn] using hf)
      · exact Or.inl (hs pivot hp hn).symm

abbrev Form (n : ℕ) := Fin (n + 1) → Bit
abbrev Table (n : ℕ) := Fin n → Fin n → Form n

variable {n : ℕ}

def evaluate (s : Fin n → Bool) : Form n →ₗ[Bit] Bit where
  toFun x := x 0 + ∑ i : Fin n, GSWSelfKey.binaryEmbed s i * x i.succ
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]; abel
  map_smul' a x := by
    simp [mul_add, Finset.mul_sum, mul_left_comm]

def constant (n : ℕ) : Form n := Fin.cons 1 (fun _ ↦ 0)

theorem eval_constant (s : Fin n → Bool) : evaluate s (constant n) = 1 := by
  simp [evaluate, constant]

def Valid (table : Table n) (s : Fin n → Bool) : Prop :=
  ∀ i j, evaluate s (table i j) =
    GSWSelfKey.binaryEmbed s i * GSWSelfKey.binaryEmbed s j

variable (table : Table n)

/-- Multiply a linear form by one unknown bit using its public product row. -/
def times (i : Fin n) (x : Form n) : Form n :=
  x 0 • table i i + ∑ j : Fin n, x j.succ • table i j

theorem eval_times (s : Fin n → Bool) (h : Valid table s) (i : Fin n) (x : Form n) :
    evaluate s (times table i x) = GSWSelfKey.binaryEmbed s i * evaluate s x := by
  unfold Valid at h
  simp only [times, map_add, map_smul, map_sum, h, GSWSelfKey.binaryEmbed_idempotent,
    smul_eq_mul]
  change _ = GSWSelfKey.binaryEmbed s i * (x 0 + ∑ j : Fin n, GSWSelfKey.binaryEmbed s j * x j.succ)
  rw [mul_add, Finset.mul_sum]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun j _ ↦ by ring

def selector : List (Fin n) → List Bool → Vector Bit (n + 1)
  | [], [] => freeze (constant n)
  | i :: is, b :: bs =>
    let x := (selector is bs).get
    freeze (if b then times table i x else x - times table i x)
  | _, _ => freeze 0

theorem eval_selector (s : Fin n → Bool) (h : Valid table s)
    (is : List (Fin n)) (bs : List Bool) :
    evaluate s (selector table is bs).get = if bs = is.map s then 1 else 0 := by
  induction is generalizing bs with
  | nil => cases bs <;> simp [selector, eval_constant]
  | cons i is ih =>
    cases bs with
    | nil => simp [selector]
    | cons b bs =>
      cases b <;> cases hi : s i <;>
        simp [selector, map_sub, eval_times table s h, ih, GSWSelfKey.binaryEmbed, hi]

def extend (labels : List (List Bool)) :=
  labels.map (false :: ·) ++ labels.map (true :: ·)

def prefixes : List (Fin n) → List (List Bool)
  | [] => [[]]
  | i :: is =>
    trim (List.finRange (n + 1)) ((extend (prefixes is)).map
      fun bs ↦ (bs, (selector table (i :: is) bs).get))

theorem prefixes_length (is : List (Fin n)) : (prefixes table is).length ≤ n + 1 := by
  cases is with
  | nil => simp [prefixes]
  | cons i is =>
    rw [prefixes]
    exact (trim_length _ _).trans (by simp)

theorem prefixes_keep (s : Fin n → Bool) (h : Valid table s) (is : List (Fin n)) :
    is.map s ∈ prefixes table is := by
  induction is with
  | nil => simp [prefixes]
  | cons i is ih =>
    have hm : (i :: is).map s ∈ extend (prefixes table is) := by
      cases hi : s i <;> simp [extend, hi, ih]
    rw [prefixes]
    apply trim_keeps _ _ (evaluate s)
    · simp
    · exact ⟨_, List.mem_map.mpr ⟨_, hm, rfl⟩, by simp [eval_selector table s h]⟩
    · intro x hx hn
      obtain ⟨bs, _, rfl⟩ := List.mem_map.mp hx
      by_contra hne
      exact hn ((eval_selector table s h _ bs).trans (ite_eq_right hne))

end FormalProof4FHE.LWE.GSWOneCircular.Elimination

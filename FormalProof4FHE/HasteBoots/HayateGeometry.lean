module
public import FormalProof4FHE.HasteBoots.HayateLookupSources

@[expose] public section
/-!
# Physical offsets in the two Rust commitment orders

The standalone Protocol 16 opening places keys before borrows.
The batch programs place keys at the end. A duplicated logical
table takes three rows, a full one six, and a switching table one.
-/
namespace FormalProof4FHE.HasteBoots.HayateGeometry

open HayateReadRows (Plan)
open HayateLocations (Version count keyCount perGate side)
open WhirTableRows (offset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 16000

variable {v : Version} {k r : ℕ}

def stride : Version → ℕ
  | .fused => 20
  | .prefixed => 19

def tables (v : Version) (k : ℕ) := stride v * k + 16

def duplicated (v : Version) (k i : ℕ) : Prop :=
  if v = .fused ∧ k = 1 then i < 16 ∨ 34 ≤ i
  else i < stride v*k ∧ (i%stride v < 16 ∨ stride v-2 ≤ i%stride v)

def height (v : Version) (k i : ℕ) := if duplicated v k i then 3 else 6

def within (v : Version) (i : ℕ) :=
  if i < 16 then 3*i
  else if i < stride v - 2 then 48 + 6*(i-16)
  else perGate v - 6 + 3*(i-(stride v-2))

def start (v : Version) (k i : ℕ) : ℕ :=
  if v = .fused ∧ k = 1 then
    if i < 16 then 3*i else if i < 34 then 48+6*(i-16) else 156+3*(i-34)
  else if i < stride v*k then
    perGate v * (i/stride v) + within v (i%stride v)
  else perGate v*k + 6*(i-stride v*k)

theorem zero (v : Version) (k : ℕ) : start v k 0 = 0 := by
  cases v <;> simp [start,within,stride,perGate]

theorem step (v : Version) (k i : ℕ) :
    start v k (i+1) = start v k i + height v k i := by
  cases v
  · by_cases single : k = 1
    · simp [start,height,duplicated,single]
      repeat' first | omega | split
    let f := fun i : ℕ => if i < 20*k then 66*(i/20) +
      (if i%20 < 16 then 3*(i%20) else if i%20 < 18 then 48+6*(i%20-16)
        else 60+3*(i%20-18)) else 66*k+6*(i-20*k)
    simp only [start,height,duplicated,single,and_false,ite_false]
    change f (i+1) = f i + (if i < 20*k ∧ (i%20 < 16 ∨ 18 ≤ i%20) then 3 else 6)
    unfold f
    repeat' first | omega | split
  let f := fun i : ℕ => if i < 19*k then 60*(i/19) +
    (if i%19 < 16 then 3*(i%19) else if i%19 < 17 then 48+6*(i%19-16)
      else 54+3*(i%19-17)) else 60*k+6*(i-19*k)
  simp only [start,height,duplicated,reduceCtorEq,false_and,ite_false]
  change f (i+1) = f i + (if i < 19*k ∧ (i%19 < 16 ∨ 17 ≤ i%19) then 3 else 6)
  unfold f
  repeat' first | omega | split

theorem end_offset (v : Version) (k : ℕ) : start v k (tables v k) = count v k := by
  cases v <;> simp [start,tables,count,stride,perGate]
  split <;> omega

theorem sum_start (v : Version) (k n : ℕ) :
    ∑ i : Fin n, height v k i.val = start v k n := by
  induction n with
  | zero => rw [zero,Finset.univ_eq_empty,Finset.sum_empty]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc,step]
    exact congrArg (· + height v k n) ih

structure Rotation (v : Version) (k : ℕ) (p : Plan r) : Prop where
  mode : p.layout.lift = true
  count : p.count = tables v k
  rows : ∀ i, p.layout.rows i = height v k i.val

structure Switching (k : ℕ) (p : Plan r) : Prop where
  mode : p.layout.lift = false
  count : p.count = keyCount k

variable {p : Plan r}

theorem Rotation.offset (h : Rotation v k p) (i : Fin p.count) :
    WhirTableRows.offset p.layout.rows i = start v k i.val := by
  simp only [WhirTableRows.offset,h.rows,Fin.val_castLE,sum_start]

theorem Rotation.address (h : Rotation v k p) (i : Fin p.count) (j : Fin (p.layout.rows i)) :
    (p.global i j).val = start v k i.val + j.val := by
  rw [Plan.offset,h.offset]

theorem Rotation.size (h : Rotation v k p) : r = HayateLocations.count v k := by
  rw [← p.size]
  unfold HayateTables.Layout.size
  simp only [h.rows,sum_start,h.count,end_offset]

theorem Switching.address (h : Switching k p) (i : Fin p.count) (j : Fin (p.layout.rows i)) :
    (p.global i j).val = i.val := by
  have hj : j.val = 0 := by
    have := p.layout.single h.mode i
    omega
  simp [Plan.offset,WhirTableRows.offset,p.layout.single h.mode,hj]

theorem Switching.size (h : Switching k p) : r = keyCount k := by
  rw [← p.size]
  simp [HayateTables.Layout.size,p.layout.single h.mode,h.count]

end
end FormalProof4FHE.HasteBoots.HayateGeometry

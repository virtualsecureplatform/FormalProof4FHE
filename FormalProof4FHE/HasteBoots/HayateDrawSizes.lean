module
public import FormalProof4FHE.HasteBoots.HayateDrawRoles

@[expose] public section
/-!
# Resource bounds on each native PQ128 request

Every nonempty vector has at least six base coordinates. The
largest permitted field and position requests both fit the
budgets used by the core-table proof, counting positions in
eight-byte words.
-/
namespace FormalProof4FHE.HasteBoots.HayateDrawSizes

open HayateDrawPlan
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
open HayateNative (Batch)
open HayateStage (mainBill keyBill)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

def Fits (d : Draw) :=
  match d.kind with
  | .prime n => 6 ≤ n ∧ n ≤ 548
  | .extension => True
  | .cosets t => 80 ≤ t ∧ t ≤ 576

def Safe (xs : List Draw) := ∀ d ∈ xs, Fits d

variable {d : Draw} {xs ys : List Draw} {n : ℕ}

theorem empty : Safe [] := by simp [Safe]
theorem cons (x : Fits d) (h : Safe xs) : Safe (d::xs) := by
  intro e he
  exact (List.mem_cons.mp he).elim (fun eq => eq.symm ▸ x) (h e)

theorem append (a : Safe xs) (b : Safe ys) : Safe (xs ++ ys) := by
  intro d h
  exact (List.mem_append.mp h).elim (a d) (b d)

theorem repeated (h : Fits d) : Safe (List.replicate n d) := by
  intro e mem
  exact (List.mem_replicate.mp mem).2.symm ▸ h

theorem many (h : Safe xs) : Safe (copies xs n) := by
  induction n with
  | zero => exact empty
  | succ n ih => exact append h ih

theorem packed (lo : 0 < n) (hi : n ≤ 27) :
    Safe (HayateDrawPlan.packed n) :=
  cons (by change 6 ≤ 8*n ∧ 8*n ≤ 548; omega)
    (cons ⟨by decide,by decide⟩ (repeated ⟨by decide,by decide⟩))

theorem shared (name : String) (lo : 0 < n) (hi : n ≤ 27) (batch : Bool) :
    Safe (HayateDrawPlan.shared name n batch) := by
  cases batch
  · exact packed lo hi
  exact cons ⟨le_rfl,by decide⟩ (many (packed lo hi))

theorem tree (n : ℕ) : Safe (HayateDrawPlan.tree n) := by
  induction n with
  | zero => exact cons trivial empty
  | succ n ih =>
    exact append ih (append (cons trivial empty)
      (append (repeated trivial) (cons trivial empty)))

theorem lookup (j n : ℕ) : Safe (HayateDrawPlan.lookup j n) :=
  append (many (cons trivial (cons trivial empty))) (tree n)

theorem batchFold (label : String) (k : ℕ) : Safe (HayateDrawPlan.batchFold label k) :=
  cons trivial (cons trivial (repeated trivial))

theorem round (k : ℕ) (ok : 80 ≤ n ∧ n ≤ 576) (h : Safe xs) :
    Safe (HayateDrawPlan.round k n xs) :=
  append (repeated trivial) (cons trivial (cons ok (cons trivial h)))

theorem last (k : ℕ) (ok : 80 ≤ n ∧ n ≤ 576) : Safe (HayateDrawPlan.last k n) :=
  append (repeated trivial) (cons ok empty)

variable (p : Protocol16BlowupProfile)

theorem enough :
    let q := queries p
    (80 ≤ q.first ∧ q.first ≤ 576) ∧ (80 ≤ q.third ∧ q.third ≤ 576) ∧
    (80 ≤ q.fourth ∧ q.fourth ≤ 576) := by
  cases p <;> decide

theorem lifted (r : ℕ) : Safe (HayateDrawPlan.lifted r (queries p)) := by
  obtain ⟨a,b,c⟩ := enough p
  exact append (batchFold _ _) (cons trivial (cons trivial
    (append (append (repeated trivial) (cons trivial (cons trivial empty)))
      (round 0 a (round 4 a (round 4 b (last 4 c)))))))

theorem plain : Safe (HayateDrawPlan.plain (queries p)) := by
  obtain ⟨a,b,_⟩ := enough p
  exact append (batchFold _ _) (cons trivial (round 0 a (round 3 a (last 2 b))))

theorem fused (k : ℕ) : Safe (HayateDrawPlan.fused k) :=
  many (append (repeated ⟨by decide,by decide⟩) (packed (by decide) (by decide)))

theorem prefixed (e : ℕ) (le : e ≤ 10) : Safe (HayateDrawPlan.prefixed e) :=
  append (packed (by omega) (by omega)) (append (repeated ⟨by decide,by decide⟩)
    (cons ⟨by decide,by decide⟩ empty))

theorem rotation (pre : Bool) (k e r : ℕ) (le : e ≤ 10) :
    Safe (HayateDrawPlan.main pre k e r (queries p)).effective := by
  refine append (shared _ (by decide) (by decide) _) (append (lookup _ _) (append ?_ (lifted p r)))
  cases pre
  · exact fused k
  exact prefixed e le

theorem switching (k e : ℕ) : Safe (key k e (queries p)).effective :=
  append (append (many (repeated ⟨by decide,by decide⟩))
    (shared _ (by decide) (by decide) _)) (append (lookup _ _)
    (append (many (packed (by decide) (by decide))) (plain p)))

theorem plan (pre : Bool) (k : ℕ) (le : k ≤ 1024) :
    Safe ((requests pre k p).filterMap Entry.effective) := by
  have bits : Nat.clog 2 k ≤ 10 := Nat.clog_le_of_le_pow le
  simp only [requests,List.filterMap_append,HayateDrawCharges.effective]
  exact append (rotation p pre _ _ _ bits) (switching p _ _)

end
end FormalProof4FHE.HasteBoots.HayateDrawSizes

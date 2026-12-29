module
public import FormalProof4FHE.HasteBoots.HayateDrawPlan

@[expose] public section
/-!
# Reading reciprocal retry positions

Each report counts completed requests, starting at one. The
underlying plan uses indices starting at zero. A repeated rejection
has the same plan index as the draw it repeats. The checker below
removes the previous retries and rejects every other kind of draw.
-/
namespace FormalProof4FHE.HasteBoots.HayateRetryPositions

open HayateDrawPlan (Entry scalar)
set_option maxHeartbeats 900000

def reciprocal := scalar "extension tuple reciprocal challenge"

def allowed (xs : List Entry) (i : ℕ) : Bool :=
  match xs[i]? with
  | some (.draw d) => d == reciprocal
  | _ => false

theorem slot (xs : List Entry) (i : ℕ) :
    allowed xs i = true ↔ xs[i]? = some (.draw reciprocal) := by
  unfold allowed
  rcases xs[i]? with _|(_|_|_|_) <;> simp

def stamp : ℕ → List ℕ → List ℕ
  | _, [] => []
  | used, i::is => (i+used+1) :: stamp (used+1) is

def decode (xs : List Entry) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | _, _, [] => some []
  | used, low, n::ns =>
    let i := n - used - 1
    if low + used < n ∧ allowed xs i then
      (decode xs (used+1) i ns).map (i :: ·)
    else none

def Legal (xs : List Entry) (is : List ℕ) :=
  is.Pairwise (· ≤ ·) ∧ ∀ i ∈ is, xs[i]? = some (.draw reciprocal)

theorem valid (xs : List Entry) (i : ℕ) (is : List ℕ) :
    Legal xs (i::is) ↔ xs[i]? = some (.draw reciprocal) ∧ Legal xs is ∧ ∀ j ∈ is, i ≤ j := by
  simp only [Legal,List.pairwise_cons,List.forall_mem_cons]
  tauto

theorem exact (xs : List Entry) (used low : ℕ) (ns is : List ℕ) :
    decode xs used low ns = some is ↔
      ns = stamp used is ∧ Legal xs is ∧ ∀ i ∈ is, low ≤ i := by
  induction ns generalizing used low is with
  | nil =>
    cases is <;> simp [decode,stamp,Legal]
  | cons n ns ih =>
    rw [decode]
    cases is with
    | nil =>
      split <;> simp [stamp]
    | cons i is =>
      rw [stamp,List.cons.injEq,valid,List.forall_mem_cons]
      split
      · next yes =>
        rw [Option.map_eq_some_iff]
        constructor
        · rintro ⟨us,h,eq⟩
          obtain ⟨rfl,rfl⟩ := List.cons.inj eq
          obtain ⟨same,legal,bound⟩ := (ih _ _ _).mp h
          exact ⟨⟨by omega,same⟩,⟨(slot _ _).mp yes.2,legal,bound⟩,by omega,
            fun j hj => le_trans (by omega) (bound j hj)⟩
        rintro ⟨⟨hn,rfl⟩,⟨_,legal,lower⟩,_⟩
        have eq : n - used - 1 = i := by omega
        rw [eq]
        exact ⟨is,(ih _ _ _).mpr ⟨rfl,legal,lower⟩,rfl⟩
      next no =>
        refine iff_of_false (by simp) ?_
        rintro ⟨⟨hn,_⟩,⟨ok,_⟩,hl,_⟩
        exact no ⟨by omega,(slot _ _).mpr (by rw [show n-used-1=i by omega];exact ok)⟩

theorem strictly (used : ℕ) (is : List ℕ) (h : is.Pairwise (· ≤ ·)) :
    (stamp used is).Pairwise (· < ·) := by
  induction is generalizing used with
  | nil => simp [stamp]
  | cons i is ih =>
    obtain ⟨all,ok⟩ := List.pairwise_cons.mp h
    rw [stamp,List.pairwise_cons]
    refine ⟨?_,ih _ ok⟩
    have larger (js : List ℕ) (t : ℕ) (ht : used < t)
        (le : ∀ j ∈ js, i ≤ j) : ∀ k ∈ stamp t js, i + used + 1 < k := by
      induction js generalizing t with
      | nil => simp [stamp]
      | cons j js tail =>
        rw [stamp,List.forall_mem_cons]
        obtain ⟨a,b⟩ := List.forall_mem_cons.mp le
        exact ⟨by omega,tail _ (by omega) b⟩
    exact larger is _ (by omega) all

theorem unique (xs : List Entry) {is js : List ℕ}
    (a : Legal xs is) (b : Legal xs js) (same : stamp 0 is = stamp 0 js) : is = js := by
  have h := (exact xs 0 0 (stamp 0 is) is).mpr ⟨rfl,a,fun _ _ => Nat.zero_le _⟩
  exact Option.some.inj (h.symm.trans
    ((exact xs 0 0 _ js).mpr ⟨same,b,fun _ _ => Nat.zero_le _⟩))

end FormalProof4FHE.HasteBoots.HayateRetryPositions

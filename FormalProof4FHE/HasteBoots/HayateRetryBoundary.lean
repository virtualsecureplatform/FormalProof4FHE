module
public import FormalProof4FHE.HasteBoots.HayateRetrySplit

@[expose] public section
/-!
# The exact switch position in the parent transcript

The reader accepts exactly the retry lists obtained by combining
independently legal reports from the two plans. The switching
frame comes after the full first plan and every retry of that plan.
-/
namespace FormalProof4FHE.HasteBoots.HayateRetryBoundary

open HayateDrawPlan (Entry main key requests queries rows)
open HayateRetryPositions (Legal stamp decode)
open HayateRetrySplit (before shift)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 1300000

variable (xs ys : List Entry) (ns : List ℕ) (start : ℕ)

def read : Option ℕ :=
  (decode (xs ++ ys) 0 0 ns).map fun is => xs.length + before xs.length is

def Split := ∃ a b, Legal xs a ∧ Legal ys b ∧
  start = xs.length + a.length ∧ ns = stamp 0 a ++ shift start (stamp 0 b)

theorem correct : read xs ys ns = some start ↔ Split xs ys ns start := by
  rw [read,Option.map_eq_some_iff]
  constructor
  · rintro ⟨is,h,rfl⟩
    obtain ⟨rfl,legal,_⟩ := (HayateRetryPositions.exact _ _ _ _ _).mp h
    obtain ⟨a,b,ha,hb,rfl⟩ := HayateRetrySplit.apart xs ys legal
    rw [HayateRetrySplit.counted xs a b ha]
    exact ⟨a,b,ha,hb,rfl,HayateRetrySplit.report ..⟩
  rintro ⟨a,b,ha,hb,rfl,rfl⟩
  refine ⟨a ++ shift xs.length b,(HayateRetryPositions.exact _ _ _ _ _).mpr
    ⟨(HayateRetrySplit.report ..).symm,HayateRetrySplit.joined xs ys a b ha hb,
      fun _ _ => Nat.zero_le _⟩,?_⟩
  rw [HayateRetrySplit.counted xs a b ha]

theorem unique {i j : ℕ} (a : Split xs ys ns i) (b : Split xs ys ns j) : i = j :=
  Option.some.inj (((correct xs ys ns i).mpr a).symm.trans ((correct xs ys ns j).mpr b))

theorem chronological (h : Split xs ys ns start) :
    ns.Pairwise (· < ·) ∧ xs.length ≤ start ∧ start ≤ xs.length + ns.length := by
  obtain ⟨a,b,ha,hb,rfl,rfl⟩ := h
  refine ⟨?_,Nat.le_add_right ..,?_⟩
  · rw [← HayateRetrySplit.report]
    exact HayateRetryPositions.strictly _ _ (HayateRetrySplit.joined xs ys a b ha hb).1
  have len (is : List ℕ) (n : ℕ) : (stamp n is).length = is.length := by
    induction is generalizing n with
    | nil => rfl
    | cons i is ih => rw [stamp,List.length_cons,List.length_cons,ih]
  rw [List.length_append,len]
  omega

variable (pre : Bool) (k : ℕ) (prof : Protocol16BlowupProfile)

def first := (main pre k (Nat.clog 2 k) (rows pre k) (queries prof)).entries
def second := (key k (Nat.clog 2 k) (queries prof)).entries

def switchStart (rejected : List ℕ) := read (first pre k prof) (second k prof) rejected

theorem plan : requests pre k prof = first pre k prof ++ second k prof := rfl

theorem switch :
    switchStart pre k prof ns = some start ↔
      Split (first pre k prof) (second k prof) ns start :=
  correct _ _ _ _

theorem empty :
    switchStart pre k prof [] = some (first pre k prof).length := rfl

end FormalProof4FHE.HasteBoots.HayateRetryBoundary

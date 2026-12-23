module
public import FormalProof4FHE.TFHE.PBSEstimateTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Inspect
open Double Triple.Dormant
open Expansion (Term expr nodes make)
variable {n g : ℕ}

def read (l : List ℕ) (i : ℕ) := l[i]?.getD 0

/-- One count per gate, no expanded tree. Stop immediately on overflow. -/
def chart (g : ℕ) : List Op → Option (List ℕ)
  | [] => some []
  | o::ps => do
    let l ← chart g ps
    let m := read l o.1 + read l o.2 + 1
    if m ≤ g then some (m::l) else none

theorem count (x y : Term n) :
    (nodes (make x y)).length = (nodes x).length + (nodes y).length + 1 := by
  rcases Expansion.either x y with h|h <;> rw [h,nodes,List.length_cons,List.length_append]
  omega

theorem reflects (n : ℕ) (os : List Op) (l : List ℕ) (h : chart g os = some l) :
    (∀ i, read l i = (nodes (expr n os i)).length) ∧ Balanced.bounds n g os := by
  induction os generalizing l with
  | nil =>
    obtain rfl := Option.some.inj h
    exact ⟨fun i => by simp [read];rfl,fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | cons o ps ih =>
    rw [chart] at h
    cases hc : chart g ps with
    | none => rw [hc] at h;contradiction
    | some w =>
      obtain ⟨hs,ht⟩ := ih w hc
      simp only [hc,Option.bind_eq_bind,Option.bind_some] at h
      split at h
      next hm =>
        obtain rfl := Option.some.inj h
        have hx : read w o.1 + read w o.2 + 1 = (nodes (expr n (o::ps) 0)).length := by
          rw [hs,hs]
          exact (count _ _).symm
        refine ⟨?_,?_⟩
        · rintro (_|i)
          · exact hx
          exact hs i
        rintro (_|i) hi
        · exact hx.symm.trans_le hm
        exact ht i (Nat.lt_of_succ_lt_succ hi)
      contradiction

/-- Primary reads contribute zero regardless of the size of the
prefix. Cache its length to skip the entire list in this case. -/
def lookup (w : ℕ × List ℕ) (i : ℕ) := if i < w.1 then read w.2 i else 0

def fast (g : ℕ) : List Op → Option (ℕ × List ℕ)
  | [] => some (0,[])
  | o::ps => do
    let w ← fast g ps
    let m := lookup w o.1 + lookup w o.2 + 1
    if m ≤ g then some (w.1+1,m::w.2) else none

theorem get (l : List ℕ) (i : ℕ) : lookup (l.length,l) i = read l i := by
  simp only [lookup]
  split
  · rfl
  next h => simp only [read,List.getElem?_eq_none (not_lt.mp h),Option.getD_none]

theorem same (g : ℕ) (os : List Op) :
    fast g os = (chart g os).map (fun w => (w.length,w)) := by
  induction os with
  | nil => rfl
  | cons o ps ih =>
    rw [fast,chart,ih]
    cases chart g ps with
    | none => rfl
    | some l =>
      simp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,get]
      split <;> rfl

theorem fast_iff (g : ℕ) (os : List Op) : (fast g os).isSome = (chart g os).isSome := by
  rw [same,Option.isSome_map]

def fits (g : ℕ) (os : List Op) := (fast g os).isSome

theorem sound (n : ℕ) (os : List Op) (h : fits g os) : Balanced.bounds n g os := by
  rw [fits,fast_iff] at h
  obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp h
  exact (reflects n os l hl).2

theorem complete (os : List Op) (h : Balanced.bounds n g os) : fits g os := by
  rw [fits,fast_iff]
  induction os with
  | nil => rfl
  | cons o ps ih =>
    obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp (show (chart g ps).isSome from
      ih fun i hi => h (i+1) (Nat.succ_lt_succ hi))
    have hs := (reflects n ps w hw).1
    have hm : read w o.1 + read w o.2 + 1 ≤ g := by
      rw [hs,hs,←count]
      exact h 0 (Nat.zero_lt_succ _)
    simp only [chart,hw,Option.bind_eq_bind,Option.bind_some,ite_eq_left hm,Option.isSome_some]
end Circuit.Inspect
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

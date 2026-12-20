module
public import FormalProof4FHE.TFHE.PBSExpansionEval
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Expansion
open Double Triple.Dormant
open Term
variable {n : ℕ} (t u x y : Term n)

open Chronology (graph number)

theorem recover (n k j : ℕ) (h : j < n+1+k) :
    number n k (Program.index (n+1) k j) = j := by
  induction k with
  | zero =>
    simp [Program.index,show j < n+1 from h,number,Nat.mod_eq_of_lt (show j < n+1 from h)]
  | succ k ih =>
    by_cases he : j = n+1+k
    · rw [he,Program.last,number]
    have hh : j < n+1+k := by omega
    rw [Program.next _ _ _ hh,number,ih hh]

theorem projected (n : ℕ) (os : List Op) (h : Program.legal (n+1) os) :
    graph n (Program.lower (n+1) os) = os.map ordered := by
  induction os with
  | nil => rfl
  | cons o ps ih =>
    rw [Program.lower,graph,Program.length_lower,ih h.2,List.map_cons]
    simp only [Chronology.edge,Program.relative,recover _ _ _ h.1.1,recover _ _ _ h.1.2]

def pair (t x : Term n) := ordered (op (schedule t) x)

theorem pairs : graph n (code t) = (schedule t).map (pair t) := by
  rw [code,projected _ _ (legal t _ (ready t)),edges,List.map_map]
  rfl

theorem left_ok (hx : x ∈ schedule t) : known (schedule t) (left x) :=
  (ready t).linked x hx _ (.inl rfl)

theorem right_ok (hx : x ∈ schedule t) : known (schedule t) (right x) :=
  (ready t).linked x hx _ (.inr rfl)

theorem unsort (p q : Op) (h : ordered p = ordered q) : p = q ∨ p = q.swap := by
  rw [ordered,ordered] at h
  split at h <;> split at h
  · exact .inl (by simpa using congrArg Prod.swap h)
  · exact .inr (by rw [←h,Prod.swap_swap])
  · exact .inr h
  exact .inl h

theorem unique (ht : normalized t) (hx : x ∈ schedule t) (hy : y ∈ schedule t)
    (h : pair t x = pair t y) : x = y := by
  have hl := normalized_node t x ht ((listed t x).mp hx)
  have hr := normalized_node t y ht ((listed t y).mp hy)
  rcases unsort (op (schedule t) x) (op (schedule t) y) h with hh|hh
  · have h₁ := identity _ _ _ (left_ok t x hx) (left_ok t y hy) (congrArg Prod.fst hh)
    have h₂ := identity _ _ _ (right_ok t x hx) (right_ok t y hy) (congrArg Prod.snd hh)
    rw [←hl,h₁,h₂,hr]
  have h₁ := identity _ _ _ (left_ok t x hx) (right_ok t y hy) (congrArg Prod.fst hh)
  have h₂ := identity _ _ _ (right_ok t x hx) (left_ok t y hy) (congrArg Prod.snd hh)
  rw [←hl,h₁,h₂,commute,hr]

theorem nodup (ht : normalized t) : (graph n (code t)).Nodup := by
  rw [pairs]
  exact (distinct t).map_on (fun _ hx _ hy => unique t _ _ ht hx hy)
end Circuit.Expansion
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

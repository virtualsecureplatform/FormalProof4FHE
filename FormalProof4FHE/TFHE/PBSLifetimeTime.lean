module
public import FormalProof4FHE.TFHE.PBSLifetimeTable
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Lifetime
open Double Triple.Dormant Hybrid Visits
open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
variable (p q r : ℕ) (tail : List Op)
local notation "N" => (tail++os)


local notation "T" => Visits.rotation bits
local notation "I" => Visits.wrong t d
variable (a : ℕ)
local notation "w" => Backward.weight
local notation "ℍ" => Backward.harmonic

local notation "k" => Visits.mark t bits g
local notation "u" => Visits.seen t bits g

/-- On the actual deterministic execution, pay only at the
first occurrence of i. This has no output or input safety test. -/
def visit (i : D) (l : List Op) (b : Op) :=
  flag (¬u x W i l ∧ k l b x W = i)

def time (i : D) := cost a (visit t bits g x W i) os tail

theorem time_zero (i : D) (hp : ¬Visits.reaches t bits g os x W tail i) :
    time t bits g os x W tail a i = 0 := by
  induction tail with
  | nil => rfl
  | cons b l ih =>
    have ht : ¬Visits.reaches t bits g os x W l i := fun he => hp ⟨Or.inl he.1,he.2⟩
    have hu : ¬(¬u x W i (l++os) ∧ k (l++os) b x W = i) :=
      fun he => hp ⟨Or.inr he.2,fun h => he.1 (Visits.grows _ _ _ _ _ _ _ i h)⟩
    unfold time at *
    rw [cost,ih ht,visit,flag_false hu,mul_zero,zero_add]

theorem occurs (i : D) (hp : Visits.reaches t bits g os x W tail i) :
    ∃ j : ℕ, os.length ≤ j ∧ j < (N).length ∧
      time t bits g os x W tail a i = w (j-a) := by
  induction tail with
  | nil => exact False.elim (hp.2 hp.1)
  | cons b l ih =>
    by_cases hj : u x W i (l++os)
    · obtain ⟨j,hj₁,hj₂,he⟩ := ih ⟨hj,hp.2⟩
      refine ⟨j,hj₁,Nat.lt_succ_of_lt hj₂,?_⟩
      unfold time at *
      rw [cost,he,visit,flag_false (fun h => h.1 hj),mul_zero,add_zero]
    refine ⟨(l++os).length,by rw [List.length_append];omega,Nat.lt_succ_self _,?_⟩
    have hz := time_zero t bits g os x W l a i (fun h => hj h.1)
    have he : k (l++os) b x W = i := Or.resolve_left hp.1 hj
    unfold time at *
    rw [cost,hz,visit,flag_true ⟨hj,he⟩,mul_one,zero_add]
    rfl

theorem capped (i : D) : time t bits g os x W tail a i ≤
    rate a os * flag (Visits.reaches t bits g os x W tail i) := by
  by_cases h : Visits.reaches t bits g os x W tail i
  · obtain ⟨j,hj,_,he⟩ := occurs t bits g os x W tail a i h
    rw [he,flag_true h,mul_one]
    exact Backward.antitone (Nat.sub_le_sub_right hj a)
  rw [time_zero _ _ _ _ _ _ _ _ _ h,flag_false h,mul_zero]
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

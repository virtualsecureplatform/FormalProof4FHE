module
public import FormalProof4FHE.TFHE.PBSAcceptScope
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Visits
open Double Triple.Dormant Hybrid
/-- A common label for all gates, without a time coordinate. -/
abbrev View (n : ℕ) (D : Type) := List Op → Op → Hybrid.Base n → Merge.Frame → D

open Merge (Frame)
variable {n : ℕ} (t : Twiddles) (d : ℕ) (bits : Fin (n+1) → Bool) (rows : RowLaws stock)
variable {D : Type} (g : View n D) (bad : D → Prop)
variable (os : List Op) (o : Op) (x : Hybrid.Base n) (W : SwitchMasks)
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))

def accurate :=
  ∀ l a, Occupancy.sufficientTag t d bits l a (g l a) bad

def intended := bit (logic (Hybrid.source bits) os) o

abbrev Label := Bool × Response.Fixed × Frame

/-- A label includes the desired output bit. The switch masks and
all switch errors remain in the experiment, outside the label. -/
def rotation : View n Label :=
  fun l a y z => (intended bits l a,Occupancy.rotation y z)

def wrong (v : Label) :=
  ¬Aggregate.close (secret v.2.1.1) d (ciphertext t v.2.1 v.2.2) v.1

theorem valid : accurate t d bits (rotation bits) (wrong t d) :=
  fun l a => Occupancy.rotation_tag t d bits l a

def mark := g os o x (Occupancy.current t bits os o x W)

def seen (i : D) : List Op → Prop
  | [] => False
  | a::l => seen i l ∨ mark t bits g l a x W = i

def enters :=
  Occupancy.admit t d bits os o x W ∧ ¬seen t bits g x W (mark t bits g os o x W) os

theorem prior_safe (hd : 42 ≤ d) (hg : accurate t d bits g bad)
    (h : ¬Tilt.failure bits t d os (batch x W)) (i : D) (hi : seen t bits g x W i os) :
    ¬bad i := by
  induction os with
  | nil => exact False.elim hi
  | cons o os ih =>
    rw [Occupancy.step_iff t d bits os o x hd] at h
    rcases hi with hi|hi
    · exact ih (fun he => h (Or.inl he)) hi
    rw [←hi]
    exact fun hb => h (Or.inr ((hg os o x _).mp hb))

theorem retained (hd : 42 ≤ d) (hg : accurate t d bits g bad) :
    (enters t d bits g os o x W ∧ bad (mark t bits g os o x W)) ↔
    (Occupancy.admit t d bits os o x W ∧ Occupancy.miss t d bits os o x (Occupancy.current t bits os o x W)) := by
  rw [←hg os o x (Occupancy.current t bits os o x W)]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hi =>
    prior_safe t d bits g bad os x W hd hg h.1.2 _ hi h.2⟩,h.2⟩⟩
end Circuit.Visits
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

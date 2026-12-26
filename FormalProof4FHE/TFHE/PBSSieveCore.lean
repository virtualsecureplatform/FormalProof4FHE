module
public import FormalProof4FHE.TFHE.PBSSieveLocal
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Sieve
open Double Triple.Dormant
variable {n : ℕ} (bits : Fin (n+1) → Bool) (t : Twiddles) (d : ℕ)
variable (rows : RowLaws stock) (os : List Op) (o : Op)
variable {p q r : ℕ}
local notation "P" => stockLaw rows (n+1)
local notation "F" => fun l => Measure.real P (Set.ofPred (Tilt.failure bits t d l))
local notation "D" => Cone.distinct n os
local notation "U" => fun l => (List.length l:ℝ) * (1/2^40)

local notation "J" => Cone.slice n os [Prod.fst o,Prod.snd o]
local notation "C" => Cone.Slice.code (Cone.slice n (o::os) [0])
local notation "T" => Expansion.expr n (o::os) 0
local notation "E" => Expansion.code T

/-- A program with only the ancestors of one output left. -/
def core (n : ℕ) (l : List Op) :=
  2263 < l.length ∧ l.length < 2^40 ∧
  (∃ v : Cone.Slice, v.code = l ∧ Chronology.clean n v ∧ Rooted.covers n v [0]) ∧
  ∀ a : Frontier.Price, a.valid 40 (1/2^50) → ¬a.accepts n l

theorem core_of_open (h : openGate n (o::os)) : core n C := by
  obtain ⟨hc,hv,hl⟩ := Rooted.properties n (o::os) [0]
  have hu := requirements os o h
  exact ⟨hu.2.2.2.2,lt_of_le_of_lt hl hu.2.1,⟨_,rfl,hc,hv⟩,
    fun a ha hs => h.2 ⟨a,ha,Or.inl hs⟩⟩

theorem saturated (h : core n os) :
    Chronology.bounded n os ∧ (Chronology.graph n os).Nodup ∧
    FanIn.regular (Chronology.graph n os).toFinset (os.length + 1) ∧
    (os.length ≤ 5117 → ¬Fiber.linked os) := by
  obtain ⟨_,_,⟨v,rfl,hv,he⟩,hu⟩ := h
  refine ⟨hv.1,hv.2.1,Rooted.regular n v [0] he,?_⟩
  intro hl hx
  apply hu _ Frontier.path_ok
  exact Or.inl ⟨hl,Frontier.monotone _ (Frontier.linked_profile _ hx).2
    (Nat.zero_le _) (Nat.zero_le _)⟩

def root_estimate (p q : ℕ) :=
  ∀ l a, core n (a::l) → moderate bits t d rows l a p q

theorem on_roots (h : root_estimate bits t d rows p q) (ho : openGate n (o::os)) :
    best (collision bits t d rows p q 41) n os o ≤ 1/2^41 := by
  have hc := core_of_open os o ho
  refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
  cases he : C with
  | nil => rw [top]; positivity
  | cons a l =>
    rw [he] at hc
    exact price bits t d rows l a (h l a hc)

theorem roots (H : Hybrid.Budget d p q) (hp : 50 ≤ p) (hu : d ≤ 69)
    (h : root_estimate bits t d rows p q) : Hybrid.goal t d bits rows := by
  intro ps
  refine (measureReal_mono (Profile.compact bits t H.low ps)).trans ?_
  refine small_gap bits t d rows _ H hp hu (each _ _ ?_)
  exact fun l a ho => on_roots bits t d rows l a h ho
end Circuit.Sieve
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

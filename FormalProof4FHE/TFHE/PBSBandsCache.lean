module
public import FormalProof4FHE.TFHE.PBSBandsSequence
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Bands
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
open Chronology (graph)
open Cone (Slice compress rename includeGate)
variable {n k b : ℕ}
theorem nohit (os : List Op) (p : Op) (hp : Fiber.readsLast p) : Cone.find os p = none := by
  cases os with
  | nil => rfl
  | cons _ _ =>
    obtain ⟨a,b⟩ := p
    change a = 0 ∨ b = 0 at hp
    rcases hp with rfl|rfl
    · rfl
    cases a <;> rfl

/-- If the latest register no longer points to index zero after
caching, there was a cache hit and at least one place has been saved. -/
theorem spare (n : ℕ) (os : List Op) (h : os.length ≤ k) :
    (compress n os).index 0 = 0 ∨ (compress n os).code.length < k := by
  cases os with
  | nil => exact Or.inl rfl
  | cons p ps =>
    rw [compress,includeGate]
    split
    · exact Or.inr (lt_of_le_of_lt (Chronology.size n ps)
        (lt_of_lt_of_le (Nat.lt_succ_self _) h))
    exact Or.inl rfl

def clean (n k b : ℕ) (r : Slice) :=
  Frontier.fits (graph n r.code).toFinset k b ∧ (r.index 0 = 0 ∨ r.code.length < k)

theorem next (r : Slice) (p : Op) (h : clean n k b r) (hp : Fiber.readsLast p) :
    clean n k b (includeGate r p) := by
  have hz (he : r.index 0 = 0) : Fiber.readsLast (rename r p) := by
    rcases hp with hl|hr
    · exact Or.inl ((congrArg r.index hl).trans he)
    exact Or.inr ((congrArg r.index hr).trans he)
  rw [includeGate]
  split
  next i hi =>
    refine ⟨h.1,Or.inr (h.2.resolve_left fun he => ?_)⟩
    rw [nohit _ _ (hz he)] at hi
    contradiction
  refine ⟨?_,Or.inl rfl⟩
  rcases h.2 with he|he
  · change Frontier.fits (graph n (rename r p::r.code)).toFinset k b
    have hh := Frontier.after r.code (rename r p) (hz he) n
    rw [graph,List.toFinset_cons]
    exact Frontier.insert _ _ (fun y hy => hh y (List.mem_toFinset.mp hy)) h.1
  exact Frontier.small (rename r p::r.code) he

theorem cache (n : ℕ) (os tail : List Op) (hc : Frontier.continues tail) (h : os.length ≤ k) :
    Frontier.fits (graph n (Cone.distinct n (tail++os))).toFinset k b := by
  suffices clean n k b (compress n (tail++os)) from this.1
  induction tail with
  | nil => exact ⟨Frontier.small _ ((Chronology.size n os).trans h),spare _ os h⟩
  | cons p ps ih => exact next _ p (ih hc.2) hc.1
end Circuit.Bands
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSLifetimeRaw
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

local notation "U" => energy t d bits rows T os p q 41 tail a
local notation "R" => overlap t d bits rows T os p q 41 tail a

/-- One comparison at the end of a fixed list suffices for every
prefix extending the paid part. Lists store the last gate first. -/
theorem prefixes (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (ha : a ≤ os.length) (hm : (N).length ≤ 2^40) (hf : (F) os ≤ a * (1/2^40))
    (hs : U ≤ 1/(15*2^40) ∨ 4096 ≤ os.length-a ∧ U ≤ 1/(10*2^40))
    {l : List Op} (hl : l <:+ tail) : (F) (l++os) ≤ (l++os).length * (1/2^40) := by
  apply through t d bits rows os tail a H.low ha hf _ hl
  apply test t d bits rows os p q tail a H hr
  rcases hs with h|⟨he,h⟩
  · exact Or.inl ⟨h,big_sum _ _ _ ha hm⟩
  exact Or.inr ⟨h,small_sum _ _ _ he hm⟩

theorem raw_prefixes (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (ha : a ≤ os.length) (hm : (N).length ≤ 2^40) (hf : (F) os ≤ a * (1/2^40))
    (hs : R ≤ 1/(15*2^40) ∨ 4096 ≤ os.length-a ∧ R ≤ 1/(10*2^40))
    {l : List Op} (hl : l <:+ tail) : (F) (l++os) ≤ (l++os).length * (1/2^40) := by
  apply prefixes t d bits rows os p q tail a H hr ha hm hf _ hl
  have hu := raw_upper t d bits rows T os p q 41 tail a
  exact hs.imp hu.trans (fun h => ⟨h.1,hu.trans h.2⟩)

theorem all_prefixes (H : Hybrid.Budget d p q) (hr : 41 ≤ p)
    (hm : os.length ≤ 2^40) (hs : overlap t d bits rows T [] p q 41 os 0 ≤ 1/(15*2^40))
    {l : List Op} (hl : l <:+ os) : (F) l ≤ l.length * (1/2^40) := by
  have hf : (F) [] ≤ (0:ℕ) * (1/2^40) := by rw [Nat.cast_zero,zero_mul];exact (Rooted.base bits t d rows).le
  simpa only [List.append_nil] using raw_prefixes t d bits rows [] p q os 0 H hr (by decide)
    (by rw [List.append_nil];exact hm) hf (Or.inl hs) hl

theorem linked_prefixes (H : Hybrid.Budget d p q) (hr : 41 ≤ p) (hu : d ≤ 69)
    (hl : Fiber.linked os) (hs : os.length = 5207) (hm : (N).length ≤ 2^40)
    (hc : overlap t d bits rows T os p q 41 tail 7 ≤ 1/(10*2^40))
    {l : List Op} (he : l <:+ tail) : (F) (l++os) ≤ (l++os).length * (1/2^40) := by
  have hf := Visits.apply_prefix t d bits rows os H.low hu hl Visits.bank
  rw [Visits.left,hs,Nat.sub_self,List.drop_zero] at hf
  exact raw_prefixes t d bits rows os p q tail 7 H hr (by omega) hm hf (Or.inr ⟨by omega,hc⟩) he
end Circuit.Lifetime
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

module
public import FormalProof4FHE.TFHE.PBSMixedCountPool
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Letters (Alphabet)
open ShuffleSum (fibres disp preimage)

open Letters (places)
variable {n : ℕ} (q : Tuple n) (a b : C) (L : List C)

theorem unit (ha : odd a) : Function.Injective (fun b => point (a*b)) := by
  obtain ⟨u,hu⟩ := undo a ha
  intro x y h
  have he : a*x = a*y := inject h
  rw [← one_mul x,← one_mul y,←hu,mul_comm a u,mul_assoc,mul_assoc,he]

def supplied := ∀ b ∈ L, 2 * L.count b + 1 ≤ count q a b

theorem enough (ha : odd a) (hs : supplied q a L) : ShuffleSum.enough q (input L.get a) := by
  rw [ShuffleSum.enough,list]
  intro x hx
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  rw [List.count_map_of_injective _ _ (unit a ha) b]
  exact hs b hb

theorem extend (r : ℕ) (hu : 2*r+1 ≤ (places q (point a)).card) (hn : 1 ∉ L)
    (hs : supplied q a L) :
    supplied q a (List.replicate r 1 ++ L) := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain rfl := (List.mem_replicate.mp hc).2
    simpa [count,List.count_append,List.count_eq_zero_of_not_mem hn] using hu
  have he : (1:C) ≠ c := by rintro rfl; contradiction
  simpa [List.count_append,List.count_replicate,he] using hs c hc

theorem single (r : ℕ) (hs : 2*r+1 ≤ count q a b) :
    supplied q a (List.replicate r b) := by
  intro u hu
  obtain rfl := (List.mem_replicate.mp hu).2
  simpa using hs

theorem selected (hu : 33 ≤ (places q (point a)).card) :
    supplied q a (List.replicate 16 1 ++ (pool q a).take 16) := by
  apply extend q a _ _ hu
  · exact fun hh => absurd (present q a _ hh).1 (by unfold large;decide)
  exact fun _ hh => (present q a _ hh).2
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

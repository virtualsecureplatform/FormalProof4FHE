module
public import FormalProof4FHE.TFHE.PBSRevisitStart
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Revisit
open Triple.Dormant
open Merge (Key Frame advanceState)
open Backward (fits bad allowed danger mass from_keys)
variable (rows : RowLaws stock) (t : Twiddles) (z : Frame)
local notation "μ" => Merge.keys rows
set_option exponentiation.threshold 8192

variable {d : ℕ} (a : Key)

theorem descend (hd : 42 ≤ d) (hh : d ≤ 55) (ha : ActiveKey (secret a.1))
    (hg : ¬heavy a) {g : ℕ} (hc : clear t z g a) (he : ¬excess t g a z)
    (m n : ℕ) (i : Bool) (hm : n+1+m ≤ g)
    (hi : Backward.fits t 55 a (stage t z a (n+1)) i) :
    ¬ danger t d m a (stage t z a (n+1)) := by
  induction m generalizing n i with
  | zero => exact fun h => h
  | succ m ih =>
    have hu := advance t z a n i ha (earlier t z a hc (by omega)) hg
      (fun he' => he ⟨n,by omega,he'⟩) hi
    intro h
    have hj : Backward.fits t d a (stage t z a (n+1)) i :=
      Radius.shrink (by omega) hh hi
    exact ih (n+1) _ (by omega) hu
      (later t (stage t z a (n+1)) a hd hh hj hu h)

theorem classify (hd : 42 ≤ d) (hh : d ≤ 55) (g : ℕ) (h : danger t d g a z) :
    stopped t g a z ∨ initial t a z ∨ heavy a ∨ excess t g a z := by
  cases g with
  | zero => exact False.elim h
  | succ n =>
    have hs : Backward.allowed t d a z := by
      have h' := h
      rw [Backward.danger,Backward.reach] at h'
      rcases h' with ⟨ha,i,hi,_⟩|⟨ha,_⟩
      · exact ⟨ha,i,hi⟩
      exact ha
    obtain ⟨ha,i,hi⟩ := hs
    by_contra! hn
    obtain ⟨hc,h₀,hg,he⟩ := hn
    have hu : Backward.fits t 55 a (advanceState t a z) (Gate.nand.truth i i) :=
      not_not.mp (fun hf => h₀ ⟨ha,i,Radius.shrink (by decide) hd hi,hf⟩)
    exact descend t z a hd hh ha hg (not_not.mp hc) he n 0 _ (by omega)
      hu (later t z a hd hh hi hu h)

/-- The measure is uniform over the initial frame only. All successors
use the original key. The estimate is simultaneous over the prefix. -/
theorem bound (hd : 42 ≤ d) (hh : d ≤ 55) {g : ℕ} (hg : g ≤ 5517) :
    mass μ (danger t d g) ≤ cost g + (1/2^124 + (1/2^896 + g*(1/2^105))) := by
  refine (add rows (fun a z => classify t z a hd hh g)).trans
    (add_le_add (shifts rows t hg) ?_)
  refine (add rows (fun _ _ => id)).trans (add_le_add (initial_le rows t) ?_)
  exact (add rows (fun _ _ => id)).trans (add_le_add (heavy_mass rows) (excess_le rows t g))
end Circuit.Revisit
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

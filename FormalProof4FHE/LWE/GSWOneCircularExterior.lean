import FormalProof4FHE.LWE.GSWOneCircularSearchRatio

/-! # A joint table preserving every product outside a hidden block -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Exterior
open Prediction Restriction Recycle High GSWSelfKey BoundedMoment

variable {q d m : ℕ} [NeZero q] (hm : m ≤ d) (a : ℕ) (χ : ProbComp (ZMod q))
local notation "N" => d.choose 2
local notation "J" => m.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "Draw" => Bits d × BatchTranscript (ZMod q) d (d.choose 2)

def outside (m : ℕ) (s : Bits d) : Vec q N :=
  fun i ↦ if i.val < m.choose 2 then 0 else Triangle.signal a s i

def inside (m : ℕ) (s : Bits d) : Vec q N :=
  fun i ↦ if i.val < m.choose 2 then Triangle.signal a s i else 0

def remove (m : ℕ) (x : Draw) : Draw := (x.1, x.2.1, x.2.2 - inside a m x.1)

def sample (d m : ℕ) := remove a m <$> Query.joint a χ d

omit [NeZero q] in
theorem phase (m : ℕ) (s : Bits d) :
    vecMul (binaryEmbed s) (adjust (q := q) a (m.choose 2) s) + outside a m s = 0 := by
  have he := adjust_phase (q := q) a (m.choose 2) s 0
  funext i
  by_cases hi : i.val < m.choose 2
  · simp [outside, hi, vecMul, dotProduct, adjust]
  · simpa [outside, hi, High.shift] using congrFun he i

def lift (b : Bits (d-m)) (X : Raw) : Raw :=
  (X.1 + adjust a J (join (Prefix.splitAt hm) Bool (Parity.emptyBits,b)), X.2)

omit [NeZero q] in
theorem known_adjust (s : Bits d) :
    adjust (q := q) a J (join (Prefix.splitAt hm) Bool
      (Parity.emptyBits, PartialSearch.known (Prefix.splitAt hm) s)) = adjust a J s := by
  obtain ⟨⟨u,b⟩,rfl⟩ := (join (Prefix.splitAt hm) Bool).surjective s
  rw [PartialSearch.known, Equiv.symm_apply_apply]
  exact (adjust_known a J hm le_rfl u b).symm

theorem law :
    evalDist (sample a χ d m) =
      evalDist ((fun x ↦ (x.1, lift hm a (PartialSearch.known (Prefix.splitAt hm) x.1) x.2))
        <$> Pair.instanceDraw d N χ) := by
  unfold sample
  rw [evalDist_map_eq_of_evalDist_eq (SearchSpectrum.diagonal (d := d) a χ)]
  simp only [map_eq_bind_pure_comp, Function.comp_def, Pair.instanceDraw, pure_bind, bind_assoc]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  let E := Equiv.addRight (adjust (q := q) a J s)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  have hs : Triangle.signal (q := q) a s - inside a m s = outside a m s := by
    funext i; simp [inside, outside]; split <;> simp
  simp only [lift, known_adjust hm, SearchSpectrum.insert, remove, E, Equiv.coe_addRight,
    vecMul_add, add_sub_assoc, hs]
  have hp := phase (q := q) a m s
  rw [eq_neg_of_add_eq_zero_left hp]
  congr 4
  abel

end FormalProof4FHE.LWE.GSWOneCircular.Exterior

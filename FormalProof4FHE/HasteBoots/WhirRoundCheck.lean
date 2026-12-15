module
public import FormalProof4FHE.HasteBoots.WhirRoundProduct

@[expose] public section
/-! Cost of one check after any scheduled prefix. The prefix need not
have passed its checks. The size bound only applies on selected branches. -/
namespace FormalProof4FHE.HasteBoots.WhirRoundCheck
open InputIndexedOracle MeasureTheory
open WhirRoundSequence
open WhirGroundQueries (answer)
open WhirRoundDistribution (next_list vector encode)
open WhirPartialQueries (fraction weight fresh_chance)
open WhirRoundProduct (prior fresh_word)
open WhirPriorQueries (Result accepted hit price transfer)
open WhirLogSelection (chosen)
open scoped Classical
noncomputable section

variable (c : Round) (plan : Schedule)
abbrev Prefix := State × Result

def contextAt (w : World) := answer (prior c plan) w

def passes (w : World) :=
  let z := contextAt c plan w
  let js := NativeIndexRequest.ordered (2^c.bits) c.count (answer (read c z.2) w).1
  ∀ j ∈ js.mergeSort.dedup, j ∈ (c.good z.1 z.2).image Fin.val

theorem passes_iff (w : World) :
    passes c plan w ↔ ∀ i, vector c plan w i ∈
      c.good (contextAt c plan w).1 (contextAt c plan w).2 := by
  unfold passes
  dsimp only
  rw [WhirJointQueries.unique_iff,next_list]
  change (∀ j ∈ encode c (vector c plan w), j ∈ _) ↔ _
  constructor
  · intro h i
    have hi := h (vector c plan w i).val (List.mem_map.mpr
      ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨k,hk,e⟩ := Finset.mem_image.mp hi
    rwa [← (Fin.ext e : k = vector c plan w i)]
  · intro h j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
    exact Finset.mem_image_of_mem _ (h i)

variable (select : Prefix → Prop)

theorem local_price (l : WhirLogSelection.Trace) (hl : l ∈ accepted (prior c plan) select) :
    price (prior c plan) (key c) c.bits c.count (fun _ z => c.good z.1 z.2) l =
      let z := chosen (prior c plan) l
      fraction c.bits (c.good z.1 z.2) ^ c.count := by
  unfold price weight
  simp only [fresh_chance _ _ _ _ c.fits _ (fresh_word c plan l hl _),
    Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem bound (r : ENNReal)
    (size : ∀ z : Prefix, select z → fraction c.bits (c.good z.1 z.2) ^ c.count ≤ r) :
    law {w | select (contextAt c plan w) ∧ passes c plan w} ≤
      law {w | select (contextAt c plan w)} * r := by
  refine (measure_mono ?_).trans (transfer (prior c plan) select (key c) c.bits c.count
    (fun _ z => c.good z.1 z.2) r ?_)
  · exact fun w h => ⟨h.1,(passes_iff c plan w).mp h.2⟩
  intro l hl
  rw [local_price c plan select l hl]
  exact size _ (Finset.mem_filter.mp hl).2

theorem cap (n bits t security : ℕ)
    (h : ((n : ℚ) / 2^bits)^t ≤ 1 / 2^security) :
    ((n : ENNReal) / 2^bits)^t ≤ 1 / 2^security := by
  have r := WhirRomSecurity.ofReal_rat_le_of_le h
  push_cast at r
  simpa (disch := positivity) only [ENNReal.ofReal_pow,ENNReal.ofReal_div_of_pos,
    ENNReal.ofReal_natCast,ENNReal.ofReal_one,ENNReal.ofReal_ofNat] using r

theorem small (n security : ℕ)
    (h : ((n : ℚ) / 2^c.bits)^c.count ≤ 1 / 2^security)
    (size : ∀ z : Prefix, select z → (c.good z.1 z.2).card ≤ n) :
    law {w | select (contextAt c plan w) ∧ passes c plan w} ≤ 1 / 2^security := by
  refine (bound c plan select (1 / 2^security) ?_).trans (mul_le_of_le_one_left' prob_le_one)
  intro z hz
  exact (pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right
    (Nat.cast_le.mpr (size z hz)) _) _).trans (cap _ _ _ _ h)

end
end FormalProof4FHE.HasteBoots.WhirRoundCheck

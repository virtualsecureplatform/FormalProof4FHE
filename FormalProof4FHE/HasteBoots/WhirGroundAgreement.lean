module
public import FormalProof4FHE.HasteBoots.WhirGroundLaw

@[expose] public section
/-! Agreement sets may depend on the sampled seed and passing nonce.
The post-grinding query vector is sampled with replacement. -/
namespace FormalProof4FHE.HasteBoots.WhirGroundAgreement
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer mine)
open WhirGroundLaw (winner selected sample joint Draws)
open WhirJointQueries (Seed Nonce)
open WhirPreludeCases (logs)
open WhirLogSelection (record chosen)
open OracleSpec OracleComp
open scoped Classical
noncomputable section

variable (bits t b : ℕ) (tr : Transcript) (q : ℕ)

abbrev Choice := Seed × Option Nonce

attribute [local irreducible] WhirGroundQueries.mine

def choices : Finset Choice := (logs (record (mine b tr q))).image (chosen (mine b tr q))

theorem member {A : Type} [DecidableEq A] (p : OracleProgram.Program A) (w : World) :
    answer p w ∈ (logs (record p)).image (chosen p) :=
  Finset.mem_image.mpr ⟨_,WhirLifetimeSearch.member p w,WhirLifetimeSearch.value p w⟩

theorem reached (w : World) : winner b tr q w ∈ choices b tr q := by
  unfold choices winner
  exact member (mine b tr q) w

attribute [local irreducible] choices

def done (a : Choice) := a.2 ≠ none

def branch (a : Choice) := {w | winner b tr q w = a ∧ done a}

def returned := selected b tr q (fun _ _ => True)

theorem branch_eq (a : Choice) :
    branch b tr q a = selected b tr q (fun s n => (s,some n) = a) := by
  ext w
  simp only [branch,selected,done,Set.mem_ofPred_eq]
  cases winner b tr q w with
  | mk s n => cases n <;> simp <;> grind

theorem split :
    returned b tr q = ⋃ a ∈ choices b tr q, branch b tr q a := by
  ext w
  constructor
  · intro h
    exact Set.mem_iUnion₂.mpr ⟨_,reached b tr q w,rfl,h.1⟩
  intro h
  obtain ⟨a,_,eq,yes⟩ := Set.mem_iUnion₂.mp h
  exact ⟨by rw [eq]; exact yes,trivial⟩

theorem partition :
    law (returned b tr q) = ∑ a ∈ choices b tr q, law (branch b tr q a) := by
  rw [split]
  have dis : Set.PairwiseDisjoint ↑(choices b tr q) (branch b tr q) :=
    fun _ _ _ _ ne => Set.disjoint_left.mpr fun _ h g => ne (h.1.symm.trans g.1)
  exact measure_biUnion_finset dis fun a _ =>
    WhirGroundLaw.measurable_choice (mine b tr q) (fun v => v = a ∧ done a)

theorem adaptive (fits : bits ≤ 64) (event : Choice → Draws bits t → Prop)
    (rate : ENNReal)
    (bound : ∀ a ∈ choices b tr q, done a →
      Pr{let d ← $ᵗ (Draws bits t)}[event a d] ≤ rate) :
    law (returned b tr q ∩ {w | event (winner b tr q w) (sample bits t b tr q w)}) ≤
      law (returned b tr q) * rate := by
  let hit := fun a => branch b tr q a ∩ {w | event a (sample bits t b tr q w)}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (choices b tr q) hit).trans ?_)
  · rintro w ⟨ok,h⟩
    exact Set.mem_iUnion₂.mpr ⟨_,reached b tr q w,⟨rfl,ok.1⟩,h⟩
  rw [partition,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro a ha
  by_cases yes : done a
  · unfold hit
    rw [branch_eq,joint bits t b tr q fits _ (event a)]
    exact mul_le_mul_of_nonneg_left (bound a ha yes) zero_le
  · have eq : branch b tr q a = ∅ := Set.eq_empty_of_forall_notMem fun _ h => yes h.2
    simp [hit,eq]

theorem all_draws (good : Finset (Fin (2^bits))) :
    Pr{let d ← $ᵗ (Draws bits t)}[∀ i, d i ∈ good] =
      ((good.card : ENNReal) / 2^bits)^t := by
  rw [SampleableType.prEvent_uniformSample,← Fintype.card_subtype,
    ColumnSampling.card_goodDraws,Fintype.card_fun]
  simp only [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,ENNReal.inv_pow,mul_pow]

theorem cosets (fits : bits ≤ 64) (good : Choice → Finset (Fin (2^bits)))
    (rate : ENNReal)
    (bound : ∀ a ∈ choices b tr q, done a → ((good a).card : ENNReal) / 2^bits ≤ rate) :
    law (returned b tr q ∩ {w | ∀ j ∈
        (WhirGroundLaw.positionsAfter bits t b tr q w).mergeSort.dedup,
        j ∈ (good (winner b tr q w)).image Fin.val}) ≤ law (returned b tr q) * rate^t := by
  refine (measure_mono ?_).trans (adaptive bits t b tr q fits
    (fun a d => ∀ i, d i ∈ good a) (rate^t) ?_)
  · rintro w ⟨ok,h⟩
    refine ⟨ok,?_⟩
    simp only [Set.mem_ofPred_eq,WhirJointQueries.unique_iff] at h ⊢
    simp only [WhirGroundLaw.positionsAfter,WhirGroundLaw.ordered] at h
    intro i
    have m := h _ (List.mem_map.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩)
    obtain ⟨j,hj,eq⟩ := Finset.mem_image.mp m
    exact (Fin.ext eq : j = sample bits t b tr q w i) ▸ hj
  intro a ha ok
  rw [all_draws]
  exact pow_le_pow_left₀ zero_le (bound a ha ok) _

theorem far {N lanes : ℕ} (fits : bits ≤ 64) (grind : b = 17 ∨ b = 18)
    (fit : q ≤ 2^64) (pos : 0 < lanes)
    (layout : Fin (2^bits) × Fin lanes ≃ Fin N) (agree : Choice → Finset (Fin N))
    (agr : ℚ) (bound : ∀ a ∈ choices b tr q, done a → ((agree a).card : ℚ) / N ≤ agr) :
    law (returned b tr q ∩ {w | ∀ j ∈
        (WhirGroundLaw.positionsAfter bits t b tr q w).mergeSort.dedup,
        j ∈ (WhirJointQueries.whole lanes layout (agree (winner b tr q w))).image Fin.val}) ≤
      (1 - WhirPowRetries.miss b ^ q) * ENNReal.ofReal (agr : ℝ)^t := by
  have ok (a) (h : a ∈ choices b tr q) (d : done a) :
      ((WhirJointQueries.whole lanes layout (agree a)).card : ENNReal) / 2^bits ≤
        ENNReal.ofReal (agr : ℝ) := by
    have r := WhirRomSecurity.ofReal_rat_le_of_le
      ((WhirJointQueries.whole_fraction pos layout (agree a)).trans (bound a h d))
    rw [Rat.cast_div,Rat.cast_natCast,Rat.cast_pow,Rat.cast_ofNat,
      ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (by positivity)] at r
    simpa using r
  have h := cosets bits t b tr q fits
    (fun a => WhirJointQueries.whole lanes layout (agree a)) _ ok
  simpa only [returned,WhirGroundLaw.success b tr q grind fit] using h

end
end FormalProof4FHE.HasteBoots.WhirGroundAgreement

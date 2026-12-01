module
public import FormalProof4FHE.HasteBoots.StructuredOpening
@[expose] public section

/-! A fixed radius decoder can fall back to zero on a word that still agrees
with a nonzero codeword on many columns. These are algebraic and uniform-column
facts, not native Fiat--Shamir executions or application attacks. -/
namespace FormalProof4FHE.HasteBoots.FixedDecoderObstruction
open ProbabilityTheory
open scoped BigOperators
noncomputable section
variable {F Position Symbol : Type} [Field F] [AddCommGroup Symbol] [Module F Symbol]
  [Fintype Position] [DecidableEq Position] [DecidableEq Symbol]

omit [DecidableEq Position] in
theorem minimum_word (C : Submodule F (Position → Symbol))
    (positive : 0 < Code.minDist (C : Set (Position → Symbol))) :
    ∃ word ∈ C, word ≠ 0 ∧ hammingDist word 0 = Code.minDist (C : Set (Position → Symbol)) := by
  classical
  let distances : Set ℕ := {d | ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ hammingDist u v = d}
  have populated : distances.Nonempty := by
    by_contra empty
    have same := Set.not_nonempty_iff_eq_empty.mp empty
    change 0 < sInf distances at positive
    rw [same,Nat.sInf_empty] at positive
    omega
  obtain ⟨u,hu,v,hv,different,distance⟩ := Nat.sInf_mem populated
  refine ⟨u-v,C.sub_mem hu hv,sub_ne_zero.mpr different,?_⟩
  have same : hammingDist (u-v) 0 = hammingDist u v := by
    simp only [hammingDist,Pi.sub_apply,Pi.zero_apply,sub_ne_zero]
  exact same.trans distance

def support (word : Position → Symbol) : Finset Position :=
  Finset.univ.filter (fun position => word position ≠ 0)

def mask (word : Position → Symbol) (kept : Finset Position) (position : Position) : Symbol :=
  if position ∈ kept then word position else 0

theorem mask_zero_distance (word : Position → Symbol) (kept : Finset Position)
    (inside : kept ⊆ support word) : hammingDist (mask word kept) 0 = kept.card := by
  have shape : Finset.univ.filter (fun position => mask word kept position ≠ 0) = kept := by
    ext position
    by_cases member : position ∈ kept
    · have nonzero := (Finset.mem_filter.mp (inside member)).2
      simp [mask,member,nonzero]
    · simp [mask,member]
  exact congrArg Finset.card shape

theorem mask_word_distance (word : Position → Symbol) (kept : Finset Position)
    (inside : kept ⊆ support word) :
    hammingDist (mask word kept) word = hammingDist word 0 - kept.card := by
  have shape : Finset.univ.filter (fun position => mask word kept position ≠ word position) =
      support word \ kept := by
    ext position
    by_cases member : position ∈ kept <;> simp [mask,member,support,ne_comm]
  change (Finset.univ.filter (fun position => mask word kept position ≠ word position)).card = _
  rw [shape,Finset.card_sdiff_of_subset inside]
  rfl

omit [DecidableEq Position] in
/-- Minimum distance and the triangle inequality exclude every nearby codeword,
not just the zero word and the selected nonzero response. -/
theorem no_nearby (C : Submodule F (Position → Symbol)) (raw : Position → Symbol)
    (radius : ℕ) (farZero : radius < hammingDist raw 0)
    (margin : hammingDist raw 0 + radius < Code.minDist (C : Set (Position → Symbol))) :
    ¬∃ source ∈ C, hammingDist raw source ≤ radius := by
  rintro ⟨source,coded,close⟩
  by_cases zero : source = 0
  · rw [zero] at close
    omega
  · have lower := Code.minDist_le_dist coded C.zero_mem zero
    have upper := hammingDist_triangle source raw 0
    rw [hammingDist_comm source raw] at upper
    omega

omit [DecidableEq Position] in
theorem decode_repeated_zero {Row : Type} [Nonempty Row] [DecidableEq (Row → Symbol)]
    (C : Submodule F (Position → Symbol)) (raw : Position → Symbol) (radius : ℕ)
    (far : ¬∃ source ∈ C, hammingDist raw source ≤ radius) :
    CommonSource.decode (C : Set (Position → Symbol)) radius (fun position (_ : Row) => raw position) = 0 := by
  apply CommonSource.decode_fallback
  rintro ⟨source,coded,close⟩
  let row := Classical.choice (inferInstance : Nonempty Row)
  exact far ⟨fun position => source position row,coded row,
    (CommonSource.row_distance_le (fun position (_ : Row) => raw position) source row).trans close⟩

/-- One mask gives an explicit fixed-word obstruction whenever the chosen
weight lies strictly between the decoder radius and distance minus radius. -/
theorem masked_word (C : Submodule F (Position → Symbol)) (weight radius : ℕ)
    (large : radius < weight)
    (small : weight+radius < Code.minDist (C : Set (Position → Symbol))) :
    ∃ raw claimed : Position → Symbol, claimed ∈ C ∧ claimed ≠ 0 ∧
      hammingDist raw 0 = weight ∧
      hammingDist raw claimed = Code.minDist (C : Set (Position → Symbol))-weight ∧
      (¬∃ source ∈ C, hammingDist raw source ≤ radius) := by
  obtain ⟨claimed,coded,nonzero,distance⟩ := minimum_word C (by omega)
  have enough : weight ≤ (support claimed).card := by
    change weight ≤ hammingDist claimed 0
    rw [distance]
    omega
  obtain ⟨kept,inside,size⟩ := Finset.exists_subset_card_eq enough
  have zeroDistance := mask_zero_distance claimed kept inside
  rw [size] at zeroDistance
  refine ⟨mask claimed kept,claimed,coded,nonzero,zeroDistance,?_,?_⟩
  · rw [mask_word_distance claimed kept inside,distance,size]
  · apply no_nearby C _ radius
    · omega
    · omega

omit [Fintype Position] [DecidableEq Position] [DecidableEq Symbol] in
theorem agrees_smul (raw claimed : Position → Symbol) (scalar : F) {queries : ℕ}
    (draw : Fin queries → Position) (agreed : ColumnOpening.Agrees raw claimed draw) :
    ColumnOpening.Agrees (scalar • raw) (scalar • claimed) draw := by
  intro index
  exact congrArg (fun value => scalar • value) (agreed index)

omit [Fintype Position] [DecidableEq Position] [DecidableEq Symbol] in
/-- Arbitrarily many scalar-combined checks on the same columns impose no
additional restriction once the original response agrees at those columns. -/
theorem shared_smul_iff {Test : Type} (raw claimed : Position → Symbol)
    (scalars : Test → F) {queries : ℕ} (draw : Fin queries → Position) :
    (ColumnOpening.Agrees raw claimed draw ∧
      ∀ test, ColumnOpening.Agrees (scalars test • raw) (scalars test • claimed) draw) ↔
        ColumnOpening.Agrees raw claimed draw :=
  ⟨And.left,fun agreed => ⟨agreed,fun test => agrees_smul raw claimed (scalars test) draw agreed⟩⟩

theorem shared_probability {Test : Type} (raw claimed : Position → Symbol)
    (scalars : Test → F) (queries : ℕ) [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[
      ColumnOpening.Agrees raw claimed draw ∧
      ∀ test, ColumnOpening.Agrees (scalars test • raw) (scalars test • claimed) draw] =
      (((Fintype.card Position-hammingDist raw claimed : ℕ) : ENNReal)/Fintype.card Position)^queries := by
  simp_rw [shared_smul_iff]
  exact ColumnOpening.probability_eq raw claimed queries

omit [Fintype Position] [DecidableEq Position] [DecidableEq Symbol] in
/-- Repeating one row across the matrix turns every random or structured
row combination into a scalar multiple of the same column word. -/
theorem combine_repeated {Row : Type} [Fintype Row] (weights : Row → F)
    (raw : Position → Symbol) :
    StructuredOpening.combine weights (fun position (_ : Row) => raw position) =
      (∑ row, weights row) • raw := by
  funext position
  simp only [StructuredOpening.combine,Pi.smul_apply]
  rw [Finset.sum_smul]

end
end FormalProof4FHE.HasteBoots.FixedDecoderObstruction

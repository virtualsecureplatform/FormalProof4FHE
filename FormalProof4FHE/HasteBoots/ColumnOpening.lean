module

public import FormalProof4FHE.HasteBoots.ColumnSampling
public import FormalProof4FHE.HasteBoots.CommonSource
public import VCVio.OracleComp.Constructions.SampleableType.Measure

@[expose] public section

/-!
# Shared-column tests after responses have been fixed

The quota counts ordered draws with replacement. Several response checks may
use the SAME draw vector; no independence between these checks is required.
The adaptive bound permits responses to depend on the earlier challenge, but
samples columns only after those responses are fixed. Production XOF freshness
and authentication remain separate obligations.
-/

open ProbabilityTheory

namespace FormalProof4FHE.HasteBoots.ColumnOpening

variable {Position Symbol : Type} [Fintype Position] [DecidableEq Position]
  [DecidableEq Symbol]

/-- A response agrees with the available word at every ordered draw. -/
def Agrees (raw claimed : Position → Symbol) {queries : ℕ}
    (draw : Fin queries → Position) : Prop := ∀ i, raw (draw i) = claimed (draw i)

/-- The ordered quota determines the probability of missing delta bad columns. -/
noncomputable def missBound (Position : Type) [Fintype Position] (queries delta : ℕ) : ENNReal :=
  (((Fintype.card Position - delta : ℕ) : ENNReal) / Fintype.card Position) ^ queries

/-- Two coded words fitting the same known columns are equal if the
missing columns and their two error budgets total less than the distance. -/
theorem eq_of_partial_columns (C : Set (Position → Symbol))
    (known : Finset Position) (raw left right : Position → Symbol)
    (leftCoded : left ∈ C) (rightCoded : right ∈ C) (leftErrors rightErrors : ℕ)
    (leftNear : (known.filter (fun i => raw i ≠ left i)).card ≤ leftErrors)
    (rightNear : (known.filter (fun i => raw i ≠ right i)).card ≤ rightErrors)
    (within : (Finset.univ \ known).card + leftErrors + rightErrors < Code.minDist C) :
    left = right := by
  let missing := Finset.univ \ known
  let leftBad := known.filter (fun i => raw i ≠ left i)
  let rightBad := known.filter (fun i => raw i ≠ right i)
  by_contra different
  have disagreement : hammingDist left right ≤ ((missing ∪ leftBad) ∪ rightBad).card := by
    unfold hammingDist
    apply Finset.card_le_card
    intro i member
    have unequal := (Finset.mem_filter.mp member).2
    by_cases present : i ∈ known
    · by_cases agrees : raw i = left i
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨present, fun eq => unequal (agrees.symm.trans eq)⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨present, agrees⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, present⟩))
  have unionBound : ((missing ∪ leftBad) ∪ rightBad).card ≤ missing.card + leftErrors + rightErrors :=
    (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add_left leftNear _)) rightNear)
  exact (Nat.not_lt_of_ge ((Code.minDist_le_dist leftCoded rightCoded different).trans
    (disagreement.trans unionBound))) within

omit [Fintype Position] [DecidableEq Symbol] in
/-- Deduplicating the transmitted columns preserves the response-check event. -/
theorem agrees_dedup_iff (raw claimed : Position → Symbol) {queries : ℕ}
    (draw : Fin queries → Position) :
    (∀ pos ∈ (List.ofFn draw).dedup, raw pos = claimed pos) ↔ Agrees raw claimed draw := by
  simp only [List.mem_dedup, List.mem_ofFn, Agrees]
  constructor
  · intro checked i
    exact checked (draw i) ⟨i, rfl⟩
  · intro checked pos ⟨i, equal⟩
    rw [← equal]
    exact checked i

/-- Exact probability of avoiding all disagreements, including repeated draws. -/
theorem probability_eq (raw claimed : Position → Symbol) (queries : ℕ)
    [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[Agrees raw claimed draw] =
      (((Fintype.card Position - hammingDist raw claimed : ℕ) : ENNReal) /
        Fintype.card Position) ^ queries := by
  classical
  let good : Finset Position := Finset.univ.filter (fun pos => raw pos = claimed pos)
  have count : (Finset.univ.filter (Agrees raw claimed (queries := queries))).card =
      good.card ^ queries := by
    rw [← Fintype.card_subtype]
    calc _ = Fintype.card {draw : Fin queries → Position // ∀ i, draw i ∈ good} := by
          apply Fintype.card_congr
          exact Equiv.subtypeEquivRight (fun draw => by simp [Agrees, good])
         _ = good.card ^ queries := ColumnSampling.card_goodDraws good queries
  have goodCard : good.card = Fintype.card Position - hammingDist raw claimed := by
    have partition := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Position)) (p := fun pos => raw pos = claimed pos)
    simp only [Finset.card_univ] at partition
    change good.card + hammingDist raw claimed = Fintype.card Position at partition
    omega
  rw [SampleableType.prEvent_uniformSample, count, goodCard, Fintype.card_fun]
  simp only [Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, mul_pow]

/-- Any established disagreement count gives a column-test bound. -/
theorem probability_le (raw claimed : Position → Symbol) (queries delta : ℕ)
    [SampleableType (Fin queries → Position)]
    (distance : delta ≤ hammingDist raw claimed) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[Agrees raw claimed draw] ≤
      (((Fintype.card Position - delta : ℕ) : ENNReal) /
        Fintype.card Position) ^ queries := by
  rw [probability_eq]
  apply pow_le_pow_left₀ zero_le
  exact ENNReal.div_le_div_right (by exact_mod_cast Nat.sub_le_sub_left distance _) _

/-- Fewer than target plus one distinct known columns means the draw
avoided all known positions outside some fixed-size subset. -/
theorem too_few_known_draws_le (known : Finset Position) (target queries : ℕ)
    [SampleableType (Fin queries → Position)] (fits : target ≤ known.card) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[(known ∩ Finset.univ.image draw).card ≤ target] ≤
      (known.card.choose target : ENNReal) * missBound Position queries (known.card - target) := by
  classical
  let candidates := known.powersetCard target
  let event (subset : candidates) (draw : Fin queries → Position) :=
    ∀ i, draw i ∉ known \ subset.val
  have included (draw : Fin queries → Position) (few : (known ∩ Finset.univ.image draw).card ≤ target) :
      ∃ subset : candidates, event subset draw := by
    obtain ⟨subset, covers, inside, size⟩ :=
      Finset.exists_subsuperset_card_eq Finset.inter_subset_left few fits
    refine ⟨⟨subset, Finset.mem_powersetCard.mpr ⟨inside, size⟩⟩, ?_⟩
    intro i outside
    have info := Finset.mem_sdiff.mp outside
    exact info.2 (covers (Finset.mem_inter.mpr ⟨info.1, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩))
  have bound (subset : candidates) :
      Pr{let draw ← $ᵗ (Fin queries → Position)}[event subset draw] ≤ missBound Position queries (known.card - target) := by
    let bad := known \ subset.val
    let test (position : Position) : Bool := decide (position ∈ bad)
    have exactly : hammingDist test (fun _ => false) = known.card - target := by
      have inside := Finset.mem_powersetCard.mp subset.property
      rw [← inside.2, ← Finset.card_sdiff_of_subset inside.1, hammingDist]
      congr 1
      ext pos
      simp [test, bad]
    have same : event subset = Agrees test (fun _ => false) (queries := queries) := by
      funext draw
      apply propext
      simp [event, Agrees, test, bad]
    rw [same, probability_eq, exactly, missBound]
  have union := prEvent_exists_le_card_mul ($ᵗ (Fin queries → Position) : ProbComp _) event bound
  have card : Fintype.card candidates = known.card.choose target := by
    change Fintype.card ↥(known.powersetCard target) = _
    rw [Fintype.card_coe, Finset.card_powersetCard]
  rw [card] at union
  exact (prEvent_mono _ _ _ included).trans union

omit [DecidableEq Symbol] in
/-- Exact probability that the entire ordered vector stays in a fixed set. -/
theorem probability_all_draws_in (allowed : Finset Position) (queries : ℕ)
    [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[∀ i, draw i ∈ allowed] =
      ((allowed.card : ENNReal) / Fintype.card Position)^queries := by
  classical
  have count : (Finset.univ.filter (fun draw : Fin queries → Position =>
      ∀ i, draw i ∈ allowed)).card = allowed.card ^ queries := by
    rw [← Fintype.card_subtype]
    exact ColumnSampling.card_goodDraws allowed queries
  rw [SampleableType.prEvent_uniformSample, count, Fintype.card_fun]
  simp only [Fintype.card_fin, Nat.cast_pow, div_eq_mul_inv, ENNReal.inv_pow, mul_pow]

/-- A fixed incorrect coded response can agree with the candidate on at
most the code's agreement budget. Availability removes missing columns
from the other positions on which the response could pass. -/
theorem falseResponse_available_bound (C : Set (Position → Symbol))
    (known fitting : Finset Position) (raw candidate claimed : Position → Symbol)
    (candidateC : candidate ∈ C) (claimedC : claimed ∈ C) (different : candidate ≠ claimed)
    (fits : ∀ position ∈ fitting, raw position = candidate position)
    (queries : ℕ) [SampleableType (Fin queries → Position)] :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[
      (∀ i, draw i ∈ known) ∧ Agrees raw claimed draw] ≤
      ((((known \ fitting).card + (Fintype.card Position - Code.minDist C) : ℕ) : ENNReal) /
        Fintype.card Position)^queries := by
  classical
  let agreement := Finset.univ.filter (fun pos => candidate pos = claimed pos)
  let allowed := known.filter (fun pos => raw pos = claimed pos)
  have agreementBound : agreement.card ≤ Fintype.card Position - Code.minDist C := by
    have partition := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset Position)) (p := fun pos => candidate pos = claimed pos)
    simp only [Finset.card_univ] at partition
    change agreement.card + hammingDist candidate claimed = Fintype.card Position at partition
    have distance := Code.minDist_le_dist candidateC claimedC different
    omega
  have cover : allowed ⊆ (known \ fitting) ∪ agreement := by
    intro pos member
    obtain ⟨present, agrees⟩ := Finset.mem_filter.mp member
    by_cases hit : pos ∈ fitting
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (fits pos hit).symm.trans agrees⟩)
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨present, hit⟩)
  have card := (Finset.card_le_card cover).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left agreementBound _))
  apply (prEvent_mono _ _ (fun draw => ∀ i, draw i ∈ allowed)
    (fun _ pass i => Finset.mem_filter.mpr ⟨pass.1 i, pass.2 i⟩)).trans
  rw [probability_all_draws_in]
  exact pow_le_pow_left₀ zero_le (ENNReal.div_le_div_right (Nat.cast_le.mpr card) _) _

/-- All draws lie in the available set, but at most `quota` distinct
drawn positions fit the candidate. Every such draw is confined to
the nonfitting available positions and one quota-sized fitting subset. -/
theorem too_few_fitting_available_draws_le (known fitting : Finset Position)
    (quota queries : ℕ)
    [SampleableType (Fin queries → Position)] (fits : quota ≤ fitting.card) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[
        (∀ i, draw i ∈ known) ∧ (fitting ∩ Finset.univ.image draw).card ≤ quota] ≤
      (fitting.card.choose quota : ENNReal) *
        ((((known \ fitting).card + quota : ℕ) : ENNReal) / Fintype.card Position)^queries := by
  classical
  let candidates := fitting.powersetCard quota
  let allowed (selected : candidates) := (known \ fitting) ∪ selected.val
  let event (selected : candidates) (draw : Fin queries → Position) :=
    ∀ i, draw i ∈ allowed selected
  have cover (draw : Fin queries → Position)
      (hit : (∀ i, draw i ∈ known) ∧ (fitting ∩ Finset.univ.image draw).card ≤ quota) :
      ∃ selected, event selected draw := by
    obtain ⟨selected, covers, inside, size⟩ :=
      Finset.exists_subsuperset_card_eq Finset.inter_subset_left hit.2 fits
    refine ⟨⟨selected, Finset.mem_powersetCard.mpr ⟨inside, size⟩⟩, fun i => ?_⟩
    by_cases fit : draw i ∈ fitting
    · exact Finset.mem_union_right _ (covers (Finset.mem_inter.mpr
        ⟨fit, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩))
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hit.1 i, fit⟩)
  have bound (selected : candidates) : Pr{let draw ← $ᵗ (Fin queries → Position)}[event selected draw] ≤
      ((((known \ fitting).card + quota : ℕ) : ENNReal) / Fintype.card Position)^queries := by
    have disjoint : Disjoint (known \ fitting) selected.val := by
      refine Finset.disjoint_left.mpr (fun pos nonfit fit => ?_)
      exact (Finset.mem_sdiff.mp nonfit).2 ((Finset.mem_powersetCard.mp selected.property).1 fit)
    have size : (allowed selected).card = (known \ fitting).card + quota := by
      exact (Finset.card_union_of_disjoint disjoint).trans
        (congrArg _ (Finset.mem_powersetCard.mp selected.property).2)
    change Pr{let draw ← $ᵗ (Fin queries → Position)}[∀ i, draw i ∈ allowed selected] ≤ _
    rw [probability_all_draws_in, size]
  have union := prEvent_exists_le_card_mul ($ᵗ (Fin queries → Position) : ProbComp _) event bound
  have card : Fintype.card candidates = fitting.card.choose quota := by
    change Fintype.card ↥(fitting.powersetCard quota) = _
    rw [Fintype.card_coe, Finset.card_powersetCard]
  rw [card] at union
  exact (prEvent_mono _ _ _ cover).trans union

/-- A false coded response to a nearby correct response must evade a fixed
distance-minus-radius set of columns. -/
theorem falseResponse_bound (C : Set (Position → Symbol)) (radius queries : ℕ)
    [SampleableType (Fin queries → Position)]
    (raw correct claimed : Position → Symbol) (correctC : correct ∈ C)
    (claimedC : claimed ∈ C) (different : correct ≠ claimed)
    (close : hammingDist raw correct ≤ radius) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[Agrees raw claimed draw] ≤
      (((Fintype.card Position - (Code.minDist C - radius) : ℕ) : ENNReal) /
        Fintype.card Position) ^ queries :=
  probability_le raw claimed queries _
    (CommonSource.falseResponse_distance C radius raw correct claimed
      correctC claimedC different close)

/-- Checking additional responses on the same columns cannot increase acceptance.
One disagreeing response suffices; there is no product of response probabilities. -/
theorem shared_bound {Test : Type} (raw claimed : Test → Position → Symbol)
    (queries delta : ℕ) [SampleableType (Fin queries → Position)]
    (witness : ∃ test, delta ≤ hammingDist (raw test) (claimed test)) :
    Pr{let draw ← $ᵗ (Fin queries → Position)}[
      ∀ test, Agrees (raw test) (claimed test) draw] ≤
      (((Fintype.card Position - delta : ℕ) : ENNReal) /
        Fintype.card Position) ^ queries := by
  obtain ⟨test, distance⟩ := witness
  exact (prEvent_mono _ _ _ (fun _ accepted => accepted test)).trans
    (probability_le (raw test) (claimed test) queries delta distance)

/-- Earlier challenges and arbitrary response choices may be correlated. Only
the later ordered column draws use a fresh uniform law. -/
theorem adaptive_shared_bound {Challenge Test : Type} (coins : ProbComp Challenge)
    (raw claimed : Challenge → Test → Position → Symbol)
    (bad : Challenge → Prop) (queries delta : ℕ)
    [SampleableType (Fin queries → Position)]
    (distance : ∀ challenge, ¬ bad challenge →
      ∃ test, delta ≤ hammingDist (raw challenge test) (claimed challenge test)) :
    Pr{let challenge ← coins; let draw ← $ᵗ (Fin queries → Position)}[
      ∀ test, Agrees (raw challenge test) (claimed challenge test) draw] ≤
      Pr{let challenge ← coins}[bad challenge] +
        (((Fintype.card Position - delta : ℕ) : ENNReal) /
          Fintype.card Position) ^ queries := by
  simpa only [prEvent_norm] using prEvent_bind_le_prEvent_add coins
    (fun challenge => do
      let draw ← $ᵗ (Fin queries → Position)
      pure (challenge, draw)) bad
    (fun pair => ∀ test, Agrees (raw pair.1 test) (claimed pair.1 test) pair.2)
    (fun challenge outside => by
      simpa only [prEvent_norm] using
        shared_bound (raw challenge) (claimed challenge) queries delta
          (distance challenge outside))

omit [DecidableEq Position] in
/-- Outside the proximity event, every coded claimed response disagrees on at
least radius+1 columns, even if it was chosen after the linear-test challenge. -/
theorem farResponse_distance (C : Set (Position → Symbol)) (radius : ℕ)
    (raw claimed : Position → Symbol) (member : claimed ∈ C)
    (far : (radius : ℕ∞) < Code.distFromCode raw C) :
    radius + 1 ≤ hammingDist raw claimed := by
  have lower := far.trans_le (Code.distFromCode_le_dist_to_mem raw claimed member)
  have strict : radius < hammingDist raw claimed := by exact_mod_cast lower
  omega

/-- A challenge-dependent coded response must either exploit the proximity event
or evade radius+1 bad columns using the later fresh draw vector. -/
theorem adaptive_far_bound {Challenge : Type} (coins : ProbComp Challenge)
    (C : Set (Position → Symbol)) (raw claimed : Challenge → Position → Symbol)
    (radius queries : ℕ) [SampleableType (Fin queries → Position)]
    (coded : ∀ challenge, claimed challenge ∈ C) :
    Pr{let challenge ← coins; let draw ← $ᵗ (Fin queries → Position)}[
      Agrees (raw challenge) (claimed challenge) draw] ≤
      Pr{let challenge ← coins}[Code.distFromCode (raw challenge) C ≤ radius] +
        (((Fintype.card Position - (radius + 1) : ℕ) : ENNReal) /
          Fintype.card Position) ^ queries := by
  have bound := adaptive_shared_bound coins
    (fun challenge (_ : Unit) => raw challenge)
    (fun challenge (_ : Unit) => claimed challenge)
    (fun challenge => Code.distFromCode (raw challenge) C ≤ radius)
    queries (radius + 1) (fun challenge outside =>
      ⟨(), farResponse_distance C radius _ _ (coded challenge) (lt_of_not_ge outside)⟩)
  simpa only [forall_const] using bound

end FormalProof4FHE.HasteBoots.ColumnOpening

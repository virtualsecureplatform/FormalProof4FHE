module
public import FormalProof4FHE.HasteBoots.NativeFinalPairedAvailability
public import FormalProof4FHE.HasteBoots.NativeFinalBackwardQuote
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalColumnCases
open InputIndexedOracle (World law)
open OracleProgram (Program run runPrefix)
open NativeRootMessage (Digest)
open NativeGoldKeySwitchInputAncestor (marker)
open NativeFinalColumnOverlapLifetime (nativeDraw firstReadTest firstReadPacketTest)
open NativeFinalPairedAvailability (AtCut)
open NativeFinalSparseSource (known)
open MeasureTheory OracleSpec OracleComp
noncomputable section

def Thin {A : Type} (program : Program A) (world : World) : Prop :=
  ∃ position, firstReadTest (fun draw => (Finset.univ.image draw).card ≤ 7)
    (runPrefix position program world).run world

def CanonicalIndexCut {A : Type} (program : Program A) (world : World) (position : ℕ) : Prop :=
  firstReadPacketTest (fun _ key _ => (NativeIndexInputView.parse key).isSome = true)
    (runPrefix position program world).run world

def LargeAt {A : Type} (program : Program A) (world : World) (position : ℕ) : Prop :=
  NativeFinalColumnOverlapLifetime.event (NativeFirstIndexSelector.selectMarked marker)
    (runPrefix position program world).run world ∧ CanonicalIndexCut program world position

def CoveredAt {A : Type} (program : Program A) (dummy : Digest) (world : World) (position : ℕ) : Prop :=
  firstReadPacketTest (fun packet key =>
    NativeFinalSparseSource.overlapTest (NativeFinalSparseSource.selected dummy packet.2 key)
      (NativeFinalSparseSource.quote (NativeFirstIndexSelector.selectMarked marker) key))
    (runPrefix position program world).run world ∧ CanonicalIndexCut program world position

def Large {A : Type} (program : Program A) (world : World) : Prop :=
  ∃ position, LargeAt program world position

def Covered {A : Type} (program : Program A) (dummy : Digest) (world : World) : Prop :=
  ∃ position, CoveredAt program dummy world position

def Backward {A : Type} (program : Program A) (world : World) : Prop :=
  ∃ position, NativeFinalBackwardQuote.event (NativeFirstIndexSelector.selectMarked marker)
    (runPrefix position program world).run world

def Geometry {A : Type} {program : Program A} {dummy : Digest} {world : World}
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    {left right : NativeGoldPcsExecution.Context}
    (first : AtCut program dummy world left cut.earlier)
    (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)) : Prop :=
    first.read.position < cut.first.position ∧
      8 ≤ (Finset.univ.image cut.firstDraw).card ∧ 8 ≤ (Finset.univ.image cut.laterDraw).card ∧
      (8 ≤ (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card ∨
        (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8 ∧
        (Finset.univ.image cut.firstDraw).card ≤ 24 ∧
        8 ≤ ((known dummy second.decoded.field.data.context second.decoded.field.data.root second.source) \
          Finset.univ.image cut.firstDraw).card)

/-- Every few-overlap pair outside the bounded events is ordered forwards,
has intermediate earlier support, and has at least eight recovered
columns outside the earlier draw. -/
theorem paired_at {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    {left right : NativeGoldPcsExecution.Context}
    (first : AtCut program dummy world left cut.earlier)
    (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (raw : nativeDraw cut.earlier world = cut.firstDraw)
    (marked : NativeFirstIndexSelector.selectMarked marker
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
        NativeFinalColumnOverlap.count) = some cut.earlier) :
    Thin program world ∨ LargeAt program world cut.first.position ∨ CoveredAt program dummy world cut.first.position ∨ Backward program world ∨
    Geometry cut first second := by
  have laterRaw := Option.some.inj
    ((NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world).symm.trans cut.draws)
  by_cases thinFirst : (Finset.univ.image cut.firstDraw).card ≤ 7
  · refine Or.inl ⟨first.read.position, ?_⟩
    simp only [firstReadTest, firstReadPacketTest, first.read.selected, Option.elim_some, raw]
    exact thinFirst
  by_cases thinSecond : (Finset.univ.image cut.laterDraw).card ≤ 7
  · refine Or.inl ⟨cut.first.position, ?_⟩
    simp only [firstReadTest, firstReadPacketTest, cut.first.selected, Option.elim_some, laterRaw]
    exact thinSecond
  by_cases backward : cut.first.position < first.read.position
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨first.read.position,
      NativeFinalBackwardQuote.observed program world _ cut first.read raw marked backward⟩)))
  have forward : first.read.position < cut.first.position := by
    have distinct := NativeFinalBackwardQuote.distinct_reads cut first.read
    omega
  have canonical : CanonicalIndexCut program world cut.first.position := by
    have parsed := (SingleOpeningChallengeLink.parse_sound _ second.decoded second.parsed right.transcript.profile).1
    obtain ⟨index, indexed, _⟩ := Option.bind_eq_some_iff.mp parsed
    simp only [CanonicalIndexCut, firstReadPacketTest, cut.first.selected, Option.elim_some, indexed, Option.isSome_some]
  by_cases few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8
  · by_cases large : 25 ≤ (Finset.univ.image cut.firstDraw).card
    · refine Or.inr (Or.inl ⟨?_, canonical⟩)
      simp only [NativeFinalColumnOverlapLifetime.event, NativeFinalColumnOverlapLifetime.select,
        cut.first.selected, Option.bind_eq_bind, Option.bind_some, marked, cut.quoted, large, ite_true,
        Option.elim_some, laterRaw]
      exact few
    by_cases outside : ((known dummy second.decoded.field.data.context second.decoded.field.data.root second.source) \
        Finset.univ.image cut.firstDraw).card ≤ 7
    · exact Or.inr (Or.inr (Or.inl ⟨NativeFinalPairedAvailability.observed_outside program dummy world _ cut first second parameters root raw marked
          (by omega) outside few, canonical⟩))
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨forward, by omega, by omega, Or.inr ⟨few, by omega, by omega⟩⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨forward, by omega, by omega, Or.inl (by omega)⟩)))

theorem paired {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (cut : NativeGoldKeySwitchInputRadixQuote.Cut program world)
    {left right : NativeGoldPcsExecution.Context}
    (first : AtCut program dummy world left cut.earlier)
    (second : AtCut program dummy world right (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count))
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (raw : nativeDraw cut.earlier world = cut.firstDraw)
    (marked : NativeFirstIndexSelector.selectMarked marker
      (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
        NativeFinalColumnOverlap.count) = some cut.earlier) :
    Thin program world ∨ Large program world ∨ Covered program dummy world ∨ Backward program world ∨
    Geometry cut first second := by
  rcases paired_at program dummy world cut first second parameters root raw marked with thin | large | covered | backward | geometry
  · exact Or.inl thin
  · exact Or.inr (Or.inl ⟨cut.first.position, large⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cut.first.position, covered⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl backward)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr geometry)))

/-- Both overlap cases use the same earlier draw encoded in the later key.
A large quoted support already covers the sparse-source overlap test. -/
def overlapTest (available : Option (Finset (Fin 32)))
    (quoted : Option NativeFinalColumnOverlap.Draw) (later : NativeFinalColumnOverlap.Draw) : Prop :=
  quoted.elim False fun earlier =>
    (25 ≤ (Finset.univ.image earlier).card ∨ NativeFinalSparseSource.overlapTest available (some earlier) later) ∧
    (Finset.univ.image earlier ∩ Finset.univ.image later).card < 8

theorem uniform_overlap (available : Option (Finset (Fin 32))) (quoted : Option NativeFinalColumnOverlap.Draw) :
    Pr{let draw ← $ᵗ NativeFinalColumnOverlap.Draw}[overlapTest available quoted draw] ≤ (1 : ENNReal)/2^133 := by
  cases quoted with
  | none => exact (prEvent_eq_zero_of_forall_not _ _ (fun _ => id)).le.trans zero_le
  | some earlier =>
    by_cases large : 25 ≤ (Finset.univ.image earlier).card
    · exact (prEvent_mono ($ᵗ NativeFinalColumnOverlap.Draw) (overlapTest available (some earlier))
        (fun draw => (Finset.univ.image earlier ∩ Finset.univ.image draw).card < 8)
        (fun _ hit => hit.2)).trans (BalancedTwoOpeningColumns.final_known_coverage _ large)
    · exact (prEvent_mono ($ᵗ NativeFinalColumnOverlap.Draw) (overlapTest available (some earlier))
        (NativeFinalSparseSource.overlapTest available (some earlier))
        (fun _ hit => hit.1.resolve_left large)).trans (NativeFinalSparseSource.uniform_overlap available (some earlier))

def overlapPacketTest {A : Type} (dummy : Digest)
    (packet : (Program A ⊕ A) × List NativeTranscript.Observation)
    (key : InputIndexedOracle.Input) (draw : NativeFinalColumnOverlap.Draw) : Prop :=
  overlapTest (NativeFinalSparseSource.selected dummy packet.2 key)
    (NativeFinalSparseSource.quote (NativeFirstIndexSelector.selectMarked marker) key) draw

set_option maxRecDepth 4096 in
theorem overlap_at_ordinal {A : Type} (program : Program A) (dummy : Digest) (world : World) (position : ℕ)
    (failure : LargeAt program world position ∨ CoveredAt program dummy world position) :
    firstReadPacketTest
      (fun packet key draw => (NativeIndexInputView.parse key).isSome = true ∧ overlapPacketTest dummy packet key draw)
      (runPrefix position program world).run world := by
  let ancestor := NativeFirstIndexSelector.selectMarked marker
  rcases failure with ⟨large, canonical⟩ | ⟨covered, canonical⟩
  · let packet := (runPrefix position program world).run
    change NativeFinalColumnOverlapLifetime.event ancestor packet world at large
    unfold NativeFinalColumnOverlapLifetime.event at large
    cases selected : NativeFinalColumnOverlapLifetime.select ancestor packet with
    | none => simp only [selected, Option.elim_none] at large
    | some pair =>
      obtain ⟨key, earlier⟩ := pair
      have decoded := selected
      unfold NativeFinalColumnOverlapLifetime.select at decoded
      simp only [Option.bind_eq_bind] at decoded
      obtain ⟨input, first, decoded⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨previous, chosen, decoded⟩ := Option.bind_eq_some_iff.mp decoded
      obtain ⟨draw, quoted, decoded⟩ := Option.bind_eq_some_iff.mp decoded
      split at decoded
      next enough =>
        cases decoded
        have quoteAt : NativeFinalSparseSource.quote ancestor key = some earlier := by
          simp only [NativeFinalSparseSource.quote, chosen, Option.bind_some, quoted]
        change firstReadPacketTest _ packet world at canonical ⊢
        change NativeFinalSparseSource.quote (NativeFirstIndexSelector.selectMarked marker) key = some earlier at quoteAt
        simp only [firstReadPacketTest, first, Option.elim_some] at canonical
        simp only [firstReadPacketTest, first, Option.elim_some, overlapPacketTest, quoteAt, overlapTest]
        simp only [selected, Option.elim_some] at large
        exact ⟨canonical, Or.inl enough, large⟩
      next => contradiction
  · let packet := (runPrefix position program world).run
    change firstReadPacketTest _ packet world at covered
    change firstReadPacketTest _ packet world at canonical ⊢
    unfold firstReadPacketTest at covered canonical ⊢
    cases first : CausalStreamExposure.firstRead OracleProgramMachine.step packet with
    | none => simp only [first, Option.elim_none] at covered
    | some key =>
      simp only [first, Option.elim_some] at covered canonical ⊢
      refine ⟨canonical, ?_⟩
      change NativeFinalSparseSource.overlapTest (NativeFinalSparseSource.selected dummy packet.2 key)
        (NativeFinalSparseSource.quote ancestor key) (nativeDraw key world) at covered
      change overlapTest (NativeFinalSparseSource.selected dummy packet.2 key)
        (NativeFinalSparseSource.quote ancestor key) (nativeDraw key world)
      cases quoted : NativeFinalSparseSource.quote ancestor key with
      | none =>
        cases available : NativeFinalSparseSource.selected dummy packet.2 key <;>
          simp only [available, quoted, NativeFinalSparseSource.overlapTest, Option.elim_none, Option.elim_some] at covered
      | some earlier =>
        rw [quoted] at covered
        simp only [overlapTest, Option.elim_some]
        refine ⟨Or.inr covered, ?_⟩
        cases available : NativeFinalSparseSource.selected dummy packet.2 key with
        | none => simp only [available, NativeFinalSparseSource.overlapTest, Option.elim_none] at covered
        | some known =>
          rw [available] at covered
          exact covered.2.2


theorem overlap_at_canonical_cut {A : Type} (program : Program A) (dummy : Digest) (world : World)
    (failure : Large program world ∨ Covered program dummy world) :
    ∃ position, firstReadPacketTest
      (fun packet key draw => (NativeIndexInputView.parse key).isSome = true ∧ overlapPacketTest dummy packet key draw)
      (runPrefix position program world).run world := by
  rcases failure with ⟨position, hit⟩ | ⟨position, hit⟩
  · exact ⟨position, overlap_at_ordinal program dummy world position (Or.inl hit)⟩
  · exact ⟨position, overlap_at_ordinal program dummy world position (Or.inr hit)⟩

theorem overlap_lifetime {A : Type} (program : Program A) (dummy : Digest) :
    law {world | Large program world ∨ Covered program dummy world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂law := by
  refine (measure_mono (t := {world | ∃ position, firstReadPacketTest (overlapPacketTest dummy)
    (runPrefix position program world).run world}) ?_).trans
    (NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program (overlapPacketTest dummy)
      _ (fun _ _ => uniform_overlap _ _))
  intro world failure
  obtain ⟨position, hit⟩ := overlap_at_canonical_cut program dummy world failure
  refine ⟨position, ?_⟩
  unfold firstReadPacketTest at hit ⊢
  cases first : CausalStreamExposure.firstRead OracleProgramMachine.step (runPrefix position program world).run with
  | none => simp only [first, Option.elim_none] at hit
  | some key =>
    simp only [first, Option.elim_some] at hit
    exact hit.2

theorem lifetime {A : Type} (program : Program A) (dummy : Digest) :
    law {world | Thin program world ∨ Large program world ∨ Covered program dummy world ∨ Backward program world} ≤
      (∫⁻ world, ((run program world).run.2.length : ENNReal) ∂law) * ((3 : ENNReal)/2^134) := by
  let work := fun world : World => ((run program world).run.2.length : ENNReal)
  let budget := ∫⁻ world, work world ∂law
  have measurable : Measurable work :=
    OracleExecutionLaw.score_measurable (OracleProgram.run_replay program) (fun packet => packet.2.length)
  have thin := NativeFinalColumnOverlapLifetime.support_at_most_seven_lifetime program
  have overlap := overlap_lifetime program dummy
  have backward := NativeFinalBackwardQuote.lifetime program (NativeFirstIndexSelector.selectMarked marker)
  have boundThin : law {world | Thin program world} ≤ budget * ((1 : ENNReal)/2^258) := by
    rw [← lintegral_mul_const _ measurable]
    exact thin
  have boundOverlap : law {world | Large program world ∨ Covered program dummy world} ≤
      budget * ((1 : ENNReal)/2^133) := by
    rw [← lintegral_mul_const _ measurable]
    exact overlap
  have boundBackward : law {world | Backward program world} ≤ budget * ((1 : ENNReal)/2^319) := by
    rw [← lintegral_mul_const _ measurable]
    exact backward
  rw [show {world | Thin program world ∨ Large program world ∨ Covered program dummy world ∨ Backward program world} =
      {world | Thin program world} ∪
        ({world | Large program world ∨ Covered program dummy world} ∪ {world | Backward program world}) by
      ext world
      exact or_congr_right or_assoc.symm]
  apply (measure_union_le _ _).trans
  apply (add_le_add boundThin (measure_union_le _ _)).trans
  apply (add_le_add le_rfl (add_le_add boundOverlap boundBackward)).trans
  rw [← mul_add, ← mul_add]
  refine mul_le_mul' le_rfl ?_
  have rate : (1 : NNReal)/2^258 + (1/2^133 + 1/2^319) ≤ 3/2^134 := by
    rw [← NNReal.coe_le_coe]
    rw [show (319 : ℕ) = 160 + 159 by decide, pow_add,
      show (258 : ℕ) = 129 + 129 by decide, pow_add]
    norm_num
  simpa only [ENNReal.coe_add, ENNReal.coe_div (by positivity : (2 : NNReal)^258 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^133 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^319 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^134 ≠ 0), ENNReal.coe_pow,
    ENNReal.coe_one, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr rate

end
end FormalProof4FHE.HasteBoots.NativeFinalColumnCases

module
public import FormalProof4FHE.HasteBoots.NativeFinalMatrixSeparation
public import FormalProof4FHE.HasteBoots.NativeFinalFixedResponse
public import FormalProof4FHE.HasteBoots.FinalSourceNoNearbyPair
public import FormalProof4FHE.HasteBoots.NativeFinalBackwardQuote
public import FormalProof4FHE.HasteBoots.OraclePrefixTrace
public import FormalProof4FHE.HasteBoots.ProgramStreamReadCoverage
public import FormalProof4FHE.HasteBoots.SingleOpeningProfileColumnNative
@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeFinalNoNearbyColumns
open NativeGoldPcsExecution (Context)
open NativeGoldSingleCandidateSeparation (Position candidate matrixBad knownAt)
open SingleOpeningRectangularData (Row)
open NativeFields (Goldilocks)
open NativeRootMessage (Digest)
open NativeRootFamilySourceSelection (Log)
open NativeFieldVector (State)
open SingleOpeningChallengeLink (View)
open NativeTranscript (Execution Observation)
open NativeIndexExposureRisk (Packet)
open OracleProgram (Program run runPrefix)
open InputIndexedOracle (Input World law)
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
noncomputable section
local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

abbrev Raw (ctx : Context) := Position ctx → Row ctx → Fin ctx.parameters.code.blockWidth.val → Goldilocks
abbrev Matrix (ctx : Context) := Fin ctx.parameters.width.val → Row ctx → Goldilocks
abbrev Response (ctx : Context) :=
  Fin ctx.parameters.width.val → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks

def matching (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (weights : Matrix ctx) (response : Response ctx) : Finset (Position ctx) :=
  open scoped Classical in
  known.filter fun position => ∀ lane,
    BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters primitive) (response lane) position =
      StructuredOpening.combine (weights lane) raw position

def NoNearby (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) : Prop :=
  ¬ ∃ coefficients : Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks,
    (ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive) known raw coefficients).card ≤ 8

abbrev Coefficients (ctx : Context) :=
  Row ctx → Fin ctx.parameters.code.messageBlocks.val → Fin ctx.parameters.code.blockWidth.val → Goldilocks

def fitting (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (coefficients : Coefficients ctx) : Finset (Position ctx) :=
  known \ ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive) known raw coefficients

theorem mem_fitting (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (coefficients : Coefficients ctx) (pos : Position ctx) :
    pos ∈ fitting ctx primitive known raw coefficients ↔ pos ∈ known ∧
      ∀ row, BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters primitive) (coefficients row) pos = raw pos row := by
  classical
  let differs := fun p => ∃ row,
    BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters primitive) (coefficients row) p ≠ raw p row
  have bad := @Finset.mem_filter _ differs (fun _ => Classical.propDecidable _) known pos
  change pos ∈ ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive) known raw coefficients ↔ _ at bad
  dsimp only [differs] at bad
  rw [fitting, Finset.mem_sdiff, bad]
  simp only [not_and, not_exists, not_not]
  exact ⟨fun h => ⟨h.1, h.2 h.1⟩, fun h => ⟨h.1, fun _ => h.2⟩⟩

/-- If the random lanes agree at eight distinct recovered positions,
separation forces every matching position to fit the same interpolant. -/
theorem matching_fits (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (weights : Matrix ctx) (response : Response ctx)
    (separated : ¬ matrixBad ctx primitive known raw weights)
    (enough : ctx.parameters.code.messageBlocks.val ≤ (matching ctx primitive known raw weights response).card) :
    ∃ selected : known.powersetCard ctx.parameters.code.messageBlocks.val,
      matching ctx primitive known raw weights response =
        fitting ctx primitive known raw
          (ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters primitive) known raw selected) := by
  classical
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  let hits := matching ctx primitive known raw weights response
  have inside (pos : Position ctx) (member : pos ∈ hits) : pos ∈ known ∧ ∀ lane,
      BlockEncoder.encode domain (response lane) pos = StructuredOpening.combine (weights lane) raw pos :=
    Finset.mem_filter.mp member
  obtain ⟨subset, covered, size⟩ := Finset.exists_subset_card_eq enough
  let selected : known.powersetCard ctx.parameters.code.messageBlocks.val :=
    ⟨subset, Finset.mem_powersetCard.mpr ⟨fun pos mem => (inside pos (covered mem)).1, size⟩⟩
  let coefficients := ResponseCoefficients.sourceCandidate domain known raw selected
  have laneEq (lane : Fin ctx.parameters.width.val) :
      response lane = ResponseCoefficients.aggregate (weights lane) coefficients :=
    ResponseCoefficients.response_eq_aggregate_on_columns domain subset raw size coefficients (weights lane) (response lane)
      (ResponseCoefficients.sourceCandidate_fits domain known raw selected)
      (fun pos mem => (inside pos (covered mem)).2 lane)
  refine ⟨selected, Finset.ext fun pos => ?_⟩
  rw [mem_fitting]
  constructor
  · intro mem
    refine ⟨(inside pos mem).1, ?_⟩
    have agrees : candidate ctx primitive known raw selected pos = raw pos := by
      by_contra differs
      apply separated ⟨selected, pos, differs, ?_⟩
      intro lane
      have checked := (inside pos mem).2 lane
      rw [laneEq lane, ResponseCoefficients.encode_aggregate] at checked
      exact checked
    exact congrFun agrees
  · intro ⟨present, fits⟩
    apply Finset.mem_filter.mpr
    refine ⟨present, fun lane => ?_⟩
    rw [laneEq lane, ResponseCoefficients.encode_aggregate]
    unfold StructuredOpening.combine
    exact Finset.sum_congr rfl (fun row _ => congrArg (fun value => weights lane row • value) (fits row))

/-- An already chosen coefficient table fitting a full subset of the
matching positions is the unique table behind all of those positions. -/
theorem prescribed_matching (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (weights : Matrix ctx) (response : Response ctx)
    (separated : ¬ matrixBad ctx primitive known raw weights)
    (points : Finset (Position ctx)) (covered : points ⊆ matching ctx primitive known raw weights response)
    (enough : ctx.parameters.code.messageBlocks.val ≤ points.card)
    (coefficients : Coefficients ctx)
    (fits : ∀ pos ∈ points, ∀ row,
      BlockEncoder.encode (GoldCommonSourceTable.domain ctx.parameters primitive) (coefficients row) pos = raw pos row) :
    matching ctx primitive known raw weights response = fitting ctx primitive known raw coefficients := by
  obtain ⟨selected, supportEq⟩ := matching_fits ctx primitive known raw weights response separated
    (enough.trans (Finset.card_le_card covered))
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  let candidate := ResponseCoefficients.sourceCandidate domain known raw selected
  obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq enough
  obtain ⟨_, _, unique⟩ := ResponseCoefficients.existsUnique_source_on_columns domain subset raw count
  have candidateFits : ∀ pos ∈ subset, ∀ row, BlockEncoder.encode domain (candidate row) pos = raw pos row := by
    intro pos member
    have present := covered (included member)
    rw [supportEq] at present
    exact ((mem_fitting ctx primitive known raw candidate pos).mp present).2
  have same := (unique candidate candidateFits).trans (unique coefficients (fun _ mem => fits _ (included mem))).symm
  exact supportEq.trans (congrArg (fitting ctx primitive known raw) same)

theorem conflicting_fitting_sets (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (first second : Coefficients ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8) (different : first ≠ second) :
    let a := fitting ctx primitive known raw first
    let b := fitting ctx primitive known raw second
    (a ∩ b).card ≤ 7 ∧ a.card + b.card ≤ known.card + 7 := by
  let a := fitting ctx primitive known raw first
  let b := fitting ctx primitive known raw second
  have overlap : (a ∩ b).card ≤ 7 := by
    by_contra! enough
    have bound : ctx.parameters.code.messageBlocks.val ≤ (a ∩ b).card := by rw [messages]; omega
    obtain ⟨subset, included, count⟩ := Finset.exists_subset_card_eq bound
    obtain ⟨candidate, _, unique⟩ := ResponseCoefficients.existsUnique_source_on_columns
      (GoldCommonSourceTable.domain ctx.parameters primitive) subset raw count
    apply different
    refine (unique first ?_).trans (unique second ?_).symm
    · intro pos member
      exact ((mem_fitting ctx primitive known raw first pos).mp (Finset.mem_inter.mp (included member)).1).2
    · intro pos member
      exact ((mem_fitting ctx primitive known raw second pos).mp (Finset.mem_inter.mp (included member)).2).2
  have union : a ∪ b ⊆ known :=
    Finset.union_subset (Finset.sdiff_subset) (Finset.sdiff_subset)
  have count := Finset.card_le_card union
  have partition := Finset.card_union_add_card_inter a b
  change (a ∩ b).card ≤ 7 ∧ a.card + b.card ≤ known.card + 7
  exact ⟨overlap, by omega⟩

/-- A third distinct fit can meet each of the two existing supports in at most seven columns. -/
theorem three_fitting_supports_total_with_overlap (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (first second other : Coefficients ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (apartFirst : other ≠ first) (apartSecond : other ≠ second) :
    (fitting ctx primitive known raw other).card + (fitting ctx primitive known raw first).card +
      (fitting ctx primitive known raw second).card ≤
      known.card + 14 + ((fitting ctx primitive known raw first) ∩ (fitting ctx primitive known raw second)).card := by
  let a := fitting ctx primitive known raw first
  let b := fitting ctx primitive known raw second
  let c := fitting ctx primitive known raw other
  have ca : (c ∩ a).card ≤ 7 :=
    (conflicting_fitting_sets ctx primitive known raw other first messages apartFirst).1
  have cb : (c ∩ b).card ≤ 7 :=
    (conflicting_fitting_sets ctx primitive known raw other second messages apartSecond).1
  have overlap : (c ∩ (a ∪ b)).card ≤ 14 := by
    rw [Finset.inter_union_distrib_left]
    exact (Finset.card_union_le _ _).trans (by omega)
  have contained : c ∪ (a ∪ b) ⊆ known :=
    Finset.union_subset Finset.sdiff_subset (Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset)
  have size := Finset.card_le_card contained
  have pair := Finset.card_union_add_card_inter a b
  have three := Finset.card_union_add_card_inter c (a ∪ b)
  change c.card + a.card + b.card ≤ known.card + 14 + (a ∩ b).card
  omega

/-- A third distinct fit can meet each of the two existing supports in at most seven columns. -/
theorem three_fitting_supports_total (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (first second other : Coefficients ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8) (different : first ≠ second)
    (apartFirst : other ≠ first) (apartSecond : other ≠ second) :
    (fitting ctx primitive known raw other).card + (fitting ctx primitive known raw first).card +
      (fitting ctx primitive known raw second).card ≤ known.card + 21 := by
  have overlap := (conflicting_fitting_sets ctx primitive known raw first second messages different).1
  have bound := three_fitting_supports_total_with_overlap ctx primitive known raw first second other
    messages apartFirst apartSecond
  omega

/-- Saturated distinct fits exhaust the recovered columns, leaving at most fourteen for any third fit. -/
theorem saturated_fitting_pair (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (first second : Coefficients ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8) (different : first ≠ second)
    (available : known.card ≤ 32)
    (total : 39 ≤ (fitting ctx primitive known raw first).card +
      (fitting ctx primitive known raw second).card) :
    let a := fitting ctx primitive known raw first
    let b := fitting ctx primitive known raw second
    a ∪ b = known ∧ (a ∩ b).card = 7 ∧
      ∀ other : Coefficients ctx, other ≠ first → other ≠ second →
        (fitting ctx primitive known raw other).card ≤ 14 := by
  let a := fitting ctx primitive known raw first
  let b := fitting ctx primitive known raw second
  have shared := (conflicting_fitting_sets ctx primitive known raw first second messages different).1
  have sub : a ∪ b ⊆ known := Finset.union_subset Finset.sdiff_subset Finset.sdiff_subset
  have bounded := Finset.card_le_card sub
  have counts := Finset.card_union_add_card_inter a b
  change (a ∩ b).card ≤ 7 at shared
  change 39 ≤ a.card + b.card at total
  have exactUnion : a ∪ b = known := Finset.eq_of_subset_of_card_le sub (by omega)
  refine ⟨exactUnion, ?_, ?_⟩
  · change (a ∩ b).card = 7
    omega
  · intro other apartFirst apartSecond
    have bound := three_fitting_supports_total ctx primitive known raw first second other messages
      different apartFirst apartSecond
    change _ + a.card + b.card ≤ _ at bound
    omega

/-- Any third fit obeys the bound from the two actual supports and the recovered column count. -/
def OnlyTwoLargeFits (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (firstSupport secondSupport : Finset ℕ) : Prop :=
  ∃ first second : Coefficients ctx,
    (fitting ctx primitive known raw first).image Fin.val = firstSupport ∧
    (fitting ctx primitive known raw second).image Fin.val = secondSupport ∧
    ∀ other : Coefficients ctx, known.card + 21 <
      (fitting ctx primitive known raw other).card + firstSupport.card + secondSupport.card →
      other = first ∨ other = second

theorem fitting_card_far (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (coefficients : Coefficients ctx)
    (far : NoNearby ctx primitive known raw) :
    (fitting ctx primitive known raw coefficients).card + 9 ≤ known.card := by
  classical
  have inside : ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive)
      known raw coefficients ⊆ known := by
    unfold ResponseCoefficients.sourceDiscrepancies
    exact @Finset.filter_subset _ _ (fun _ => Classical.propDecidable _) known
  have partition := Finset.card_sdiff_add_card_eq_card inside
  have distant : 8 < (ResponseCoefficients.sourceDiscrepancies (GoldCommonSourceTable.domain ctx.parameters primitive)
      known raw coefficients).card := Nat.lt_of_not_ge (fun close => far ⟨coefficients, close⟩)
  unfold fitting
  omega

/-- The separator pins each matching set to a single candidate on the
same frozen source. Conflicting candidates limit the combined support. -/
theorem paired_matching (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx)
    (firstWeights secondWeights : Matrix ctx) (firstResponse secondResponse : Response ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (far : NoNearby ctx primitive known raw)
    (firstSeparated : ¬ matrixBad ctx primitive known raw firstWeights)
    (secondSeparated : ¬ matrixBad ctx primitive known raw secondWeights)
    (firstEnough : ctx.parameters.code.messageBlocks.val ≤ (matching ctx primitive known raw firstWeights firstResponse).card)
    (secondEnough : ctx.parameters.code.messageBlocks.val ≤ (matching ctx primitive known raw secondWeights secondResponse).card) :
    let a := matching ctx primitive known raw firstWeights firstResponse
    let b := matching ctx primitive known raw secondWeights secondResponse
    a.card + 9 ≤ known.card ∧ b.card + 9 ≤ known.card ∧
      (a = b ∨ ((a ∩ b).card ≤ 7 ∧ a.card + b.card ≤ known.card + 7 ∧
        OnlyTwoLargeFits ctx primitive known raw (a.image Fin.val) (b.image Fin.val))) := by
  obtain ⟨first, firstEq⟩ := matching_fits ctx primitive known raw firstWeights firstResponse firstSeparated firstEnough
  obtain ⟨second, secondEq⟩ := matching_fits ctx primitive known raw secondWeights secondResponse secondSeparated secondEnough
  let domain := GoldCommonSourceTable.domain ctx.parameters primitive
  let firstCoeff := ResponseCoefficients.sourceCandidate domain known raw first
  let secondCoeff := ResponseCoefficients.sourceCandidate domain known raw second
  have firstBound := fitting_card_far ctx primitive known raw firstCoeff far
  have secondBound := fitting_card_far ctx primitive known raw secondCoeff far
  rw [← firstEq] at firstBound
  rw [← secondEq] at secondBound
  refine ⟨firstBound, secondBound, ?_⟩
  by_cases same : firstCoeff = secondCoeff
  · exact Or.inl (firstEq.trans ((congrArg (fitting ctx primitive known raw) same).trans secondEq.symm))
  · have limit := conflicting_fitting_sets ctx primitive known raw firstCoeff secondCoeff messages same
    dsimp only [firstCoeff, secondCoeff, domain] at limit
    rw [← firstEq, ← secondEq] at limit
    refine Or.inr ⟨limit.1, limit.2, ?_⟩
    refine ⟨firstCoeff, secondCoeff, congrArg (Finset.image Fin.val) firstEq.symm,
      congrArg (Finset.image Fin.val) secondEq.symm, ?_⟩
    intro other enough
    by_cases firstSame : other = firstCoeff
    · exact Or.inl firstSame
    · by_cases secondSame : other = secondCoeff
      · exact Or.inr secondSame
      · have small := three_fitting_supports_total ctx primitive known raw firstCoeff secondCoeff other
          messages same firstSame secondSame
        rw [Finset.card_image_of_injective _ Fin.val_injective,
          Finset.card_image_of_injective _ Fin.val_injective, firstEq, secondEq] at enough
        exact (Nat.not_lt_of_ge small enough).elim

theorem matching_card (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (known : Finset (Position ctx)) (raw : Raw ctx) (weights : Matrix ctx) (response : Response ctx)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (available : known.card ≤ 24) (far : NoNearby ctx primitive known raw)
    (separated : ¬ matrixBad ctx primitive known raw weights) :
    (matching ctx primitive known raw weights response).card ≤ 15 := by
  classical
  let hits := matching ctx primitive known raw weights response
  by_contra! large
  have enough : ctx.parameters.code.messageBlocks.val ≤ hits.card := by
    rw [messages]
    change 15 < hits.card at large
    omega
  obtain ⟨selected, fits⟩ := matching_fits ctx primitive known raw weights response separated enough
  have bound := fitting_card_far ctx primitive known raw
    (ResponseCoefficients.sourceCandidate (GoldCommonSourceTable.domain ctx.parameters primitive) known raw selected) far
  rw [← fits] at bound
  omega

def confined {bits count : ℕ} (limit : ℕ) (hits : State → Finset (Fin (2^bits)))
    (state : State) (draw : Fin count → Fin (2^bits)) : Prop :=
  state.remaining = 0 ∧ (hits state).card ≤ limit ∧ ∀ i, draw i ∈ hits state

def rate (limit : ℕ) : ENNReal := ((limit : ENNReal)/32)^128

private theorem confined_uniform {bits count : ℕ} (domain : 2^bits = 32) (quota : count = 128)
    (limit : ℕ) (hits : State → Finset (Fin (2^bits))) (state : State) :
    Pr{let draw ← $ᵗ (Fin count → Fin (2^bits))}[confined limit hits state draw] ≤ rate limit := by
  by_cases cap : (hits state).card ≤ limit
  · apply (prEvent_mono ($ᵗ (Fin count → Fin (2^bits))) _ (fun draw => ∀ i, draw i ∈ hits state)
      (fun _ h => h.2.2)).trans
    rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin,
      congrArg (fun d : ℕ => (((hits state).card : ENNReal) / (d : ENNReal))^count) domain, quota]
    simp only [Nat.cast_ofNat]
    have larger : (((hits state).card : ℕ) : ENNReal) ≤ limit := by exact_mod_cast cap
    exact pow_le_pow_left' (ENNReal.div_le_div_right larger 32) _
  · rw [(SampleableType.prEvent_uniformSample_eq_zero_iff (confined limit hits state)).mpr (fun _ h => cap h.2.1)]
    exact zero_le

theorem confined_fuel_mono (profile : Digest) (view : View) (bits limit : ℕ) (hits : State → Finset (Fin (2^bits))) :
    Monotone (fun fuel => {world | SingleOpeningFieldColumnLaw.event profile fuel view bits (confined limit hits) world}) := by
  intro first later ordered world member
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
  have done : (SingleOpeningFieldColumnLaw.collected profile first view world).1.remaining = 0 := by
    change SingleOpeningFieldColumnLaw.event profile first view bits (confined limit hits) world at member
    unfold SingleOpeningFieldColumnLaw.event at member
    cases draws : NativeIndexFirstReadLaw.values bits (view.column.index.request profile).transcript view.column.index.label
        view.column.index.domain view.column.index.count world with
    | none => simp only [draws, Option.elim_none] at member
    | some draw => simp only [draws, Option.elim_some] at member; exact member.1
  have state : (SingleOpeningFieldColumnLaw.collected profile (first + extra) view world).1 =
      (SingleOpeningFieldColumnLaw.collected profile first view world).1 := by
    unfold SingleOpeningFieldColumnLaw.collected
    rw [NativeFieldVector.execute_add]
    dsimp only
    unfold SingleOpeningFieldColumnLaw.collected at done
    rw [NativeFieldVector.execute_complete NativeFields.goldilocksModulus extra _ world done]
  change SingleOpeningFieldColumnLaw.event profile (first + extra) view bits (confined limit hits) world
  change SingleOpeningFieldColumnLaw.event profile first view bits (confined limit hits) world at member
  simpa only [SingleOpeningFieldColumnLaw.event, state] using member

/-- The random matching set may depend on the actual field collector,
whose evaluation leaves the distinct column stream fresh. -/
theorem confined_eventual {S A : Type} {past : World → Execution (S ⊕ A)} (replay : ObservationReplay.Replayable past)
    (profile : Digest) (view : View) (input : Input)
    (parsed : SingleOpeningChallengeLink.parse input = some view)
    (step : S → OracleMachine.Command S A) (world : World)
    (selected : CausalStreamExposure.firstRead step (past world).run = some input)
    (bits : ℕ) (power : view.column.index.domain.val = 2^bits)
    (domain : 2^bits = 32) (quota : view.column.index.count.val = 128)
    (limit : ℕ) (hits : State → Finset (Fin (2^bits))) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel, SingleOpeningFieldColumnLaw.event profile fuel view bits (confined limit hits) other} ≤
      rate limit := by
  let events := fun fuel => {other | SingleOpeningFieldColumnLaw.event profile fuel view bits (confined limit hits) other}
  have growing : Monotone events := confined_fuel_mono profile view bits limit hits
  have union : {other | ∃ fuel, SingleOpeningFieldColumnLaw.event profile fuel view bits (confined limit hits) other} =
      ⋃ fuel, events fuel := by ext other; simp [events]
  rw [union, growing.measure_iUnion]
  apply iSup_le
  intro fuel
  have positive : law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := law) positive
  change (law[|{other | (past other).run = (past world).run}])
    {other | SingleOpeningFieldColumnLaw.event profile fuel view bits (confined limit hits) other} ≤ _
  rw [SingleOpeningFieldColumnLaw.conditional_uniform replay profile fuel view input parsed step world selected bits power]
  exact (lintegral_mono (fun current => confined_uniform domain quota limit hits
    (SingleOpeningFieldColumnLaw.collected profile fuel view current).1)).trans_eq (by simp)

def afterOpening {P : Type} (past : World → Execution P) (profile : Digest) (fuel : ℕ)
    (view : View) (world : World) :
    Execution (((P × List Observation) × (State × Option NativeIndexRequest.Result)) ⊕ Unit) :=
  OracleProgramHistory.extend past (fun _ => SingleOpeningChallengeScope.openingReads profile fuel view) world >>=
    fun result => pure (.inl result)

theorem afterOpening_replay {P : Type} {past : World → Execution P} (replay : ObservationReplay.Replayable past)
    (profile : Digest) (fuel : ℕ) (view : View) :
    ObservationReplay.Replayable (afterOpening past profile fuel view) :=
  ObservationReplay.bind_replay (OracleProgramHistory.replay replay _) (fun result =>
    ObservationReplay.pure_replay (Sum.inl (β := Unit) result))

theorem afterOpening_run {P : Type} (past : World → Execution P) (profile : Digest) (fuel : ℕ)
    (view : View) (world : World) :
    (afterOpening past profile fuel view world).run =
      (.inl ((past world).run, (run (SingleOpeningChallengeScope.openingReads profile fuel view) world).run.1),
        (past world).run.2 ++ (run (SingleOpeningChallengeScope.openingReads profile fuel view) world).run.2) := by
  simp only [afterOpening, ObservationReplay.run_bind, OracleProgramHistory.run_extend,
    CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- The second column event retains the same conditional rate even after
the earlier opening's remaining field and index reads have been replayed. -/
theorem confined_after_other_opening {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (world : World) (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (selected : CausalStreamExposure.firstRead step (past world).run = some second)
    (profile : Digest) (fuel bits : ℕ) (power : right.column.index.domain.val = 2^bits)
    (domain : 2^bits = 32) (quota : right.column.index.count.val = 128)
    (limit : ℕ) (hits : State → Finset (Fin (2^bits))) :
    (law[|{other | (afterOpening past profile fuel left other).run =
      (afterOpening past profile fuel left world).run}])
      {other | ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right bits (confined limit hits) other} ≤
      rate limit := by
  let proceed : ((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) →
      OracleMachine.Command (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result)) Unit :=
    fun state => .read second 0 1 (fun _ => state)
  have unseen : CausalStreamExposure.seen (past world).run.2 second = false := by
    unfold CausalStreamExposure.firstRead at selected
    split at selected <;> simp at selected
    obtain ⟨before, rfl⟩ := selected
    exact before.2
  have extra := SingleOpeningChallengeScope.opening_reads_unseen first second left right firstParsed secondParsed
    distinct profile fuel world
  have nextRead : CausalStreamExposure.firstRead proceed (afterOpening past profile fuel left world).run = some second := by
    simp only [afterOpening_run, CausalStreamExposure.firstRead,
      CausalSeedExposure.request, proceed, CausalStreamExposure.seen, List.any_append]
    change (if 0 < 1 ∧ (CausalStreamExposure.seen (past world).run.2 second ||
      CausalStreamExposure.seen (run (SingleOpeningChallengeScope.openingReads profile fuel left) world).run.2 second) =
        false then some second else none) = some second
    simp [unseen, extra]
  exact confined_eventual (afterOpening_replay replay profile fuel left) profile right second secondParsed proceed
    world nextRead bits power domain quota limit hits

theorem after_opening_product {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (world : World) (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (selected : CausalStreamExposure.firstRead step (past world).run = some second)
    (profile : Digest) (fuel rightBits : ℕ)
    (firstEvent : World → Prop)
    (recognized : (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) ⊕ Unit) ×
      List Observation → Prop)
    (certifies : ∀ current, recognized (afterOpening past profile fuel left current).run ↔ firstEvent current)
    (power : right.column.index.domain.val = 2^rightBits) (domain : 2^rightBits = 32)
    (quota : right.column.index.count.val = 128)
    (limit : ℕ) (hits : State → Finset (Fin (2^rightBits))) :
    (law[|{other | (past other).run = (past world).run}])
      {other | firstEvent other ∧
        ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined limit hits) other} ≤
      rate limit * (law[|{other | (past other).run = (past world).run}])
        {other | firstEvent other} := by
  let later := afterOpening past profile fuel left
  let secondEvent := {other | ∃ horizon,
    SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined limit hits) other}
  let earlier (packet : (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) ⊕ Unit) ×
      List Observation) := packet.1.elim Prod.fst (fun _ => (past world).run)
  let marked (packet : (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) ⊕ Unit) ×
      List Observation) := earlier packet = (past world).run ∧ recognized packet
  have projects (other : World) : earlier (later other).run = (past other).run := by
    rw [show later = afterOpening past profile fuel left from rfl, afterOpening_run]
    rfl
  have mark_eq (other : World) :
      marked (later other).run ↔ (past other).run = (past world).run ∧ firstEvent other := by
    unfold marked
    rw [projects]
    exact and_congr_right' (certifies other)
  have measurable : MeasurableSet secondEvent := by
    rw [show secondEvent = ⋃ horizon, {other |
        SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined limit hits) other} by
      ext other; simp [secondEvent]]
    exact MeasurableSet.iUnion fun horizon =>
      SingleOpeningFieldColumnLaw.event_measurable replay profile horizon right rightBits (confined limit hits)
  have bound := OracleHistoryComposition.recorded_inter_le replay (afterOpening_replay replay profile fuel left)
    earlier projects world marked secondEvent measurable (rate limit) (by
      intro other recognized
      have same := ((mark_eq other).mp recognized).1
      have read : CausalStreamExposure.firstRead step (past other).run = some second := by rw [same]; exact selected
      exact confined_after_other_opening replay step other first second left right firstParsed secondParsed distinct
        read profile fuel rightBits power domain quota limit hits)
  change (law[|{other | (past other).run = (past world).run}])
    {other | firstEvent other ∧ other ∈ secondEvent} ≤
    rate limit * (law[|{other | (past other).run = (past world).run}]) {other | firstEvent other}
  rw [NativeShakeProjection.conditional_event_congr replay world
    (fun other => firstEvent other ∧ other ∈ secondEvent)
    (fun other => marked (later other).run ∧ other ∈ secondEvent)
    (fun other same => and_congr_left' (by rw [mark_eq, same]; simp)),
    NativeShakeProjection.conditional_event_congr replay world firstEvent (fun other => marked (later other).run)
      (fun other same => by rw [mark_eq, same]; simp)]
  exact bound

theorem other_opening_product {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (world : World) (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (selected : CausalStreamExposure.firstRead step (past world).run = some second)
    (profile : Digest) (fuel leftBits rightBits : ℕ)
    (firstTest : State → (Fin left.column.index.count.val → Fin (2^leftBits)) → Prop)
    (power : right.column.index.domain.val = 2^rightBits) (domain : 2^rightBits = 32)
    (quota : right.column.index.count.val = 128)
    (limit : ℕ) (hits : State → Finset (Fin (2^rightBits))) :
    (law[|{other | (past other).run = (past world).run}])
      {other | SingleOpeningFieldColumnLaw.event profile fuel left leftBits firstTest other ∧
        ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined limit hits) other} ≤
      rate limit * (law[|{other | (past other).run = (past world).run}])
        {other | SingleOpeningFieldColumnLaw.event profile fuel left leftBits firstTest other} := by
  let recognized (packet : (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) ⊕ Unit) ×
      List Observation) := packet.1.elim (fun result =>
    (result.2.2.bind fun draw => NativeGoldPcsDraws.typed leftBits left.column.index.count.val draw.draws).elim
      False (firstTest result.2.1)) (fun _ => False)
  apply after_opening_product replay step world first second left right firstParsed secondParsed distinct selected
    profile fuel rightBits _ recognized ?_ power domain quota limit hits
  intro other
  rw [afterOpening_run, SingleOpeningChallengeScope.opening_reads_result]
  rfl

theorem quoted_opening_product {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (world : World) (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (selected : CausalStreamExposure.firstRead step (past world).run = some second)
    (profile : Digest) (bits : ℕ) (firstCount : left.column.index.count.val = 128)
    (target : Fin 1024 → InputIndexedOracle.Byte)
    (power : right.column.index.domain.val = 2^bits) (domain : 2^bits = 32)
    (quota : right.column.index.count.val = 128) (limit : ℕ) (hits : State → Finset (Fin (2^bits))) :
    (law[|{other | (past other).run = (past world).run}])
      {other | InputIndexedOracle.block other first 0 1024 = target ∧
        ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right bits (confined limit hits) other} ≤
      rate limit * ((1 : ENNReal) / 256^(1024 - (NativeFinalBackwardQuote.knownOffsets (past world).run.2 first 1024).card)) := by
  let recognized (packet : (((S ⊕ A) × List Observation) × (State × Option NativeIndexRequest.Result) ⊕ Unit) ×
      List Observation) := NativeTranscript.Observation.output first 0 (List.ofFn target) ∈ packet.2
  have certifies (other : World) :
      recognized (afterOpening past profile 0 left other).run ↔ InputIndexedOracle.block other first 0 1024 = target := by
    constructor
    · intro member
      have agrees := (afterOpening_replay replay profile 0 left).truthful other
        (.output first 0 (List.ofFn target)) member
      change InputIndexedOracle.bytes other first 0 (List.ofFn target).length = List.ofFn target at agrees
      rw [List.length_ofFn] at agrees
      exact List.ofFn_inj.mp agrees
    · intro actual
      have parsed := (SingleOpeningChallengeLink.parse_sound first left firstParsed profile).1
      have key := SingleOpeningColumnInputView.parse_sound first left.column parsed profile
      have inputEq : NativeTranscript.requestInput (NativeIndexRequest.prepare (left.column.index.request profile).transcript
        left.column.index.domain) left.column.index.label (left.column.index.count.val * 8) = first := key.1
      have log := congrArg Prod.snd (NativeIndexRequest.run_request (left.column.index.request profile).transcript
        left.column.index.label left.column.index.domain left.column.index.count other key.2.1)
      dsimp only at log
      rw [inputEq] at log
      change NativeTranscript.Observation.output first 0 (List.ofFn target) ∈
        (afterOpening past profile 0 left other).run.2
      rw [afterOpening_run, SingleOpeningChallengeScope.opening_reads_log, log, firstCount]
      apply List.mem_append_right
      apply List.mem_append_right
      change NativeTranscript.Observation.output first 0 (List.ofFn target) ∈
        [.start first, .output first 0 (List.ofFn (InputIndexedOracle.block other first 0 1024))]
      rw [actual]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  apply (after_opening_product replay step world first second left right firstParsed secondParsed distinct selected
    profile 0 bits _ recognized certifies power domain quota limit hits).trans
  exact mul_le_mul' le_rfl (NativeFinalBackwardQuote.raw_quote_conditional replay world first 1024 target)

theorem other_opening_eventual_product {S A : Type} {past : World → Execution (S ⊕ A)}
    (replay : ObservationReplay.Replayable past) (step : S → OracleMachine.Command S A)
    (world : World) (first second : Input) (left right : View)
    (firstParsed : SingleOpeningChallengeLink.parse first = some left)
    (secondParsed : SingleOpeningChallengeLink.parse second = some right)
    (distinct : first ≠ second) (selected : CausalStreamExposure.firstRead step (past world).run = some second)
    (profile : Digest) (leftBits rightBits leftLimit rightLimit : ℕ)
    (leftHits : State → Finset (Fin (2^leftBits))) (rightHits : State → Finset (Fin (2^rightBits)))
    (power : right.column.index.domain.val = 2^rightBits) (domain : 2^rightBits = 32)
    (quota : right.column.index.count.val = 128) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (∃ fuel, SingleOpeningFieldColumnLaw.event profile fuel left leftBits (confined leftLimit leftHits) other) ∧
        ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined rightLimit rightHits) other} ≤
      rate rightLimit * (law[|{other | (past other).run = (past world).run}])
        {other | ∃ fuel, SingleOpeningFieldColumnLaw.event profile fuel left leftBits (confined leftLimit leftHits) other} := by
  let events := fun fuel => {other | SingleOpeningFieldColumnLaw.event profile fuel left leftBits
    (confined leftLimit leftHits) other ∧
      ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined rightLimit rightHits) other}
  have growing : Monotone events := by
    rintro early late ordered other ⟨firstTested, secondTested⟩
    exact ⟨confined_fuel_mono profile left leftBits leftLimit leftHits ordered firstTested, secondTested⟩
  rw [show {other | (∃ fuel, SingleOpeningFieldColumnLaw.event profile fuel left leftBits
        (confined leftLimit leftHits) other) ∧
        ∃ horizon, SingleOpeningFieldColumnLaw.event profile horizon right rightBits (confined rightLimit rightHits) other} =
      ⋃ fuel, events fuel by ext other; simp [events, exists_and_right]]
  rw [growing.measure_iUnion]
  apply iSup_le
  intro fuel
  apply (other_opening_product replay step world first second left right firstParsed secondParsed distinct selected profile fuel
    leftBits rightBits (confined leftLimit leftHits) power domain quota rightLimit rightHits).trans
  exact mul_le_mul' le_rfl (measure_mono (fun _ member => ⟨fuel, member⟩))

def recovered (dummy : Digest) (ctx : Context) (decoded : View) (source : Log) :=
  knownAt dummy decoded.field.data.context decoded.field.data.root ctx.parameters.code source

def nativeHits (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (decoded : View) (source : Log) (state : State) : Finset (Position ctx) :=
  matching ctx primitive (recovered dummy ctx decoded source)
    (SingleOpeningConcreteColumnFamily.source dummy ctx decoded source)
    (SingleOpeningRecoveredMatrix.random ctx state)
    (fun lane => RowLayout.padded (SingleOpeningFixedResponseData.testMessages ctx decoded.column.opening lane))

def event {S A : Type} (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (step : S → OracleMachine.Command S A) (packet : Packet S A) (world : World) : Prop :=
  match SingleOpeningProfileColumnExposure.select ctx step packet with
  | none => False
  | some decoded =>
    match SingleOpeningFirstFieldSource.recover dummy packet.2 decoded.field with
    | none => False
    | some source => ∃ fuel, SingleOpeningFieldColumnLaw.event ctx.transcript.profile fuel decoded
        (NativeGoldBlockCode.logSize ctx.parameters.code) (confined limit (nativeHits dummy ctx primitive decoded source)) world

theorem event_limit_mono {S A : Type} (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (lower upper : ℕ) (ordered : lower ≤ upper)
    (step : S → OracleMachine.Command S A) (packet : Packet S A) (world : World)
    (tested : event dummy ctx primitive lower step packet world) :
    event dummy ctx primitive upper step packet world := by
  cases selected : SingleOpeningProfileColumnExposure.select ctx step packet with
  | none => simp only [event, selected] at tested
  | some decoded =>
    cases found : SingleOpeningFirstFieldSource.recover dummy packet.2 decoded.field with
    | none => simp only [event, selected, found] at tested
    | some source =>
      simp only [event, selected, found] at tested ⊢
      obtain ⟨fuel, confinedAt⟩ := tested
      refine ⟨fuel, ?_⟩
      unfold SingleOpeningFieldColumnLaw.event at confinedAt ⊢
      cases draws : NativeIndexFirstReadLaw.values (NativeGoldBlockCode.logSize ctx.parameters.code)
        (decoded.column.index.request ctx.transcript.profile).transcript decoded.column.index.label
        decoded.column.index.domain decoded.column.index.count world with
      | none => simp only [draws, Option.elim_none] at confinedAt
      | some draw =>
        simp only [draws, Option.elim_some] at confinedAt ⊢
        exact ⟨confinedAt.1, confinedAt.2.1.trans ordered, confinedAt.2.2⟩

/-- A confinement failure at a specified interpreter position. -/
def FailureAt {A : Type} (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (program : Program A) (world : World) (position : ℕ) (limit : ℕ := 15) : Prop :=
  event dummy ctx primitive limit OracleProgramMachine.step (runPrefix position program world).run world

def Failure {A : Type} (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (program : Program A) (world : World) (limit : ℕ := 15) : Prop :=
  ∃ position, event dummy ctx primitive limit OracleProgramMachine.step (runPrefix position program world).run world

theorem FailureAt.failure {A : Type} {dummy : Digest} {ctx : Context}
    {primitive : GoldCommonSourceTable.Primitive ctx.parameters} {program : Program A} {world : World}
    {position limit : ℕ} (hit : FailureAt dummy ctx primitive program world position limit) :
    Failure dummy ctx primitive program world limit :=
  ⟨position, hit⟩

def score {A : Type} (ctx : Context) (limit : ℕ) (packet : Packet (Program A) A) : ENNReal :=
  (SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet).elim 0 (fun _ => rate limit)

theorem conditional_score {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32)
    (quota : ctx.parameters.queries.val = 128) (position : ℕ) (world : World) :
    (law[|{other | (runPrefix position program other).run = (runPrefix position program world).run}])
      {other | event dummy ctx primitive limit OracleProgramMachine.step (runPrefix position program other).run other} ≤
      score ctx limit (runPrefix position program world).run := by
  let step := OracleProgramMachine.step (A := A)
  let packet := (runPrefix position program world).run
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world
    (fun other => event dummy ctx primitive limit step (runPrefix position program other).run other)
    (fun other => event dummy ctx primitive limit step packet other) (by intro other same; rw [same])]
  change _ ≤ score ctx limit packet
  cases selected : SingleOpeningProfileColumnExposure.select ctx step packet with
  | none => simp only [event, score, step, selected, Option.elim_none, Set.ofPred_false, measure_empty, le_refl]
  | some decoded =>
    obtain ⟨input, first, parsed, _, _, power, count, _⟩ :=
      SingleOpeningProfileColumnExposure.selected_link ctx step packet decoded selected
    have countEq : decoded.column.index.count.val = 128 := (congrArg Fin.val count).trans quota
    cases found : SingleOpeningFirstFieldSource.recover dummy packet.2 decoded.field with
    | none => simp only [event, score, step, selected, found, Set.ofPred_false, measure_empty, zero_le, Option.elim_some]
    | some source =>
      simpa only [event, score, step, selected, found, Option.elim_some] using
        confined_eventual (OracleProgram.prefix_replay position program) ctx.transcript.profile decoded input parsed
          step world first _ power size countEq limit (nativeHits dummy ctx primitive decoded source)

theorem event_measurable {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (limit position : ℕ) :
    MeasurableSet {world | event dummy ctx primitive limit OracleProgramMachine.step
      (runPrefix position program world).run world} := by
  let replay := OracleProgram.prefix_replay position program
  apply OracleProgramHistory.event_measurable replay
  intro packet
  cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
  | none => simp only [event, selected, Set.ofPred_false]; exact MeasurableSet.empty
  | some decoded =>
    cases found : SingleOpeningFirstFieldSource.recover dummy packet.2 decoded.field with
    | none => simp only [event, selected, found, Set.ofPred_false]; exact MeasurableSet.empty
    | some source =>
      simp only [event, selected, found]
      rw [show {world | ∃ fuel, SingleOpeningFieldColumnLaw.event ctx.transcript.profile fuel decoded
          (NativeGoldBlockCode.logSize ctx.parameters.code)
          (confined limit (nativeHits dummy ctx primitive decoded source)) world} =
          ⋃ fuel, {world | SingleOpeningFieldColumnLaw.event ctx.transcript.profile fuel decoded
            (NativeGoldBlockCode.logSize ctx.parameters.code)
            (confined limit (nativeHits dummy ctx primitive decoded source)) world} by ext world; simp]
      exact MeasurableSet.iUnion fun fuel => SingleOpeningFieldColumnLaw.event_measurable replay
        ctx.transcript.profile fuel decoded _ _

/-- The canonical field collector and atomic index request both replay
from their literal read observations when those reads are already recorded. -/
theorem field_column_event_replay (profile : Digest) (fuel : ℕ) (view : View) (bits : ℕ)
    (test : State → (Fin view.column.index.count.val → Fin (2^bits)) → Prop)
    (world other : World) (log : List NativeTranscript.Observation)
    (truthful : ObservationReplay.Agrees world log) (agrees : ObservationReplay.Agrees other log)
    (fieldCovered : ObservationReplay.footprint (SingleOpeningFieldColumnLaw.collected profile fuel view world).2 ⊆
      ObservationReplay.footprint log)
    (columnCovered : ObservationReplay.footprint
      (run (NativeIndexRequest.request (view.column.index.request profile).transcript view.column.index.label
        view.column.index.domain view.column.index.count) world).run.2 ⊆ ObservationReplay.footprint log) :
    SingleOpeningFieldColumnLaw.event profile fuel view bits test other ↔
      SingleOpeningFieldColumnLaw.event profile fuel view bits test world := by
  let state := NativeFieldVector.initial (view.field.phase profile) view.field.count.val
  let collect := NativeFieldVector.collect NativeFields.goldilocksModulus fuel state
  let column := NativeIndexRequest.request (view.column.index.request profile).transcript view.column.index.label
    view.column.index.domain view.column.index.count
  have same := ObservationReplay.same_of_agrees world other log truthful agrees
  have fieldEq := ObservationReplay.replay_of_same (OracleProgram.run_replay collect) world other (by
    intro coordinate present
    rw [NativeFieldVector.run_collect] at present
    exact same coordinate (fieldCovered present))
  rw [NativeFieldVector.run_collect, NativeFieldVector.run_collect] at fieldEq
  have columnEq := ObservationReplay.replay_of_same (OracleProgram.run_replay column) world other
    (fun coordinate present => same coordinate (columnCovered present))
  unfold SingleOpeningFieldColumnLaw.event NativeIndexFirstReadLaw.values
  change (((run column other).run.1.bind _).elim False (test (SingleOpeningFieldColumnLaw.collected profile fuel view other).1)) ↔
    (((run column world).run.1.bind _).elim False (test (SingleOpeningFieldColumnLaw.collected profile fuel view world).1))
  rw [columnEq, show SingleOpeningFieldColumnLaw.collected profile fuel view other =
    SingleOpeningFieldColumnLaw.collected profile fuel view world from fieldEq]

def CoveredConfinement {A : Type} (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (limit : ℕ)
    (selected : Packet (Program A) A) (log : List NativeTranscript.Observation) (world : World) : Prop :=
  ∃ decoded source fuel,
    SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step selected = some decoded ∧
    SingleOpeningFirstFieldSource.recover dummy selected.2 decoded.field = some source ∧
    ObservationReplay.footprint (SingleOpeningFieldColumnLaw.collected ctx.transcript.profile fuel decoded world).2 ⊆
      ObservationReplay.footprint log ∧
    ObservationReplay.footprint (run (NativeIndexRequest.request (decoded.column.index.request ctx.transcript.profile).transcript
      decoded.column.index.label decoded.column.index.domain decoded.column.index.count) world).run.2 ⊆
      ObservationReplay.footprint log ∧
    SingleOpeningFieldColumnLaw.event ctx.transcript.profile fuel decoded
      (NativeGoldBlockCode.logSize ctx.parameters.code) (confined limit (nativeHits dummy ctx primitive decoded source)) world

theorem covered_confinement_replay {A : Type} (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (limit : ℕ)
    (selected : Packet (Program A) A) (log : List NativeTranscript.Observation) (world other : World)
    (covered : CoveredConfinement dummy ctx primitive limit selected log world)
    (truthful : ObservationReplay.Agrees world log) (agrees : ObservationReplay.Agrees other log) :
    event dummy ctx primitive limit OracleProgramMachine.step selected other := by
  obtain ⟨decoded, source, fuel, chosen, found, field, columns, success⟩ := covered
  simp only [event, chosen, found]
  exact ⟨fuel, (field_column_event_replay ctx.transcript.profile fuel decoded _ _ world other log truthful agrees field columns).mpr success⟩

/-- A pair of fixed selecting ordinals has the product rate when the first
confinement event is already recorded at the second selection. -/
theorem recorded_pair_rate {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first later left right : ℕ) (total : left + right ≤ 39)
    (ordered : first ≤ later) (recorded : Packet (Program A) A → Prop)
    (certified : ∀ world, recorded (runPrefix later program world).run →
      event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program world).run world)
    (world : World) :
    (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
      {other | recorded (runPrefix later program other).run ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix later program other).run other}
      ≤ (1 : ENNReal)/2^183 := by
  obtain ⟨earlier, refines⟩ := OraclePrefixTrace.packet_projection program first later ordered
  let firstReplay := OracleProgram.prefix_replay first program
  let laterReplay := OracleProgram.prefix_replay later program
  have bounded (limit position : ℕ) (current : World) :
      score ctx limit (runPrefix position program current).run ≤ rate limit := by
    unfold score
    cases SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (runPrefix position program current).run <;> simp
  have second := OracleHistoryComposition.recorded_inter_le firstReplay laterReplay earlier refines world recorded
    {other | event dummy ctx primitive right OracleProgramMachine.step (runPrefix later program other).run other}
    (event_measurable program dummy ctx primitive right later) (rate right)
    (fun current _ => (conditional_score program dummy ctx primitive right size quota later current).trans
      (bounded right later current))
  have initial := (conditional_score program dummy ctx primitive left size quota first world).trans
    (bounded left first world)
  have firstMass :
      (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
        {other | recorded (runPrefix later program other).run} ≤ rate left :=
    (measure_mono (fun other => certified other)).trans initial
  calc
    _ ≤ rate right * _ := second
    _ ≤ rate right * rate left := mul_le_mul' le_rfl firstMass
    _ ≤ _ := by rw [mul_comm]; exact FinalSourceNoNearbyPair.confined_pair_rate left right total

theorem covered_pair_rate {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first later left right : ℕ) (total : left + right ≤ 39) (ordered : first ≤ later) (world : World) :
    (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
      {other | CoveredConfinement dummy ctx primitive left (runPrefix first program other).run
          (runPrefix later program other).run.2 other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix later program other).run other}
      ≤ (1 : ENNReal)/2^183 := by
  obtain ⟨earlier, refines⟩ := OraclePrefixTrace.packet_projection program first later ordered
  let recorded : Packet (Program A) A → Prop := fun packet =>
    ∃ current, (runPrefix later program current).run = packet ∧
      CoveredConfinement dummy ctx primitive left (earlier packet) packet.2 current
  apply (measure_mono (t := {other | recorded (runPrefix later program other).run ∧
      event dummy ctx primitive right OracleProgramMachine.step (runPrefix later program other).run other}) ?_).trans
  · apply recorded_pair_rate program dummy ctx primitive size quota first later left right total ordered recorded _ world
    intro current present
    obtain ⟨source, same, covered⟩ := present
    have truthful := (OracleProgram.prefix_replay later program).truthful source
    rw [same] at truthful
    rw [refines] at covered
    exact covered_confinement_replay dummy ctx primitive left _ _ source current covered truthful
      ((OracleProgram.prefix_replay later program).truthful current)
  · intro current present
    refine ⟨⟨current, rfl, ?_⟩, present.2⟩
    rw [refines]
    exact present.1

theorem ordered_pair_conditional {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first later left right : ℕ) (ordered : first < later) (world : World) :
    (law[|{other | (runPrefix later program other).run = (runPrefix later program world).run}])
      {other | event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix later program other).run other} ≤
      rate right * (law[|{other | (runPrefix later program other).run = (runPrefix later program world).run}])
        {other | event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other} := by
  let step := OracleProgramMachine.step (A := A)
  let early := (runPrefix first program world).run
  let late := (runPrefix later program world).run
  let p := fun other => event dummy ctx primitive left step (runPrefix first program other).run other
  let q := fun other => event dummy ctx primitive right step (runPrefix later program other).run other
  let pFixed := fun other => event dummy ctx primitive left step early other
  let qFixed := fun other => event dummy ctx primitive right step late other
  obtain ⟨project, refines⟩ := OraclePrefixTrace.packet_projection program first later ordered.le
  have freeze (other : World) (same : (runPrefix later program other).run = late) : p other ↔ pFixed other := by
    have copied := (refines other).symm.trans ((congrArg project same).trans (refines world))
    change event dummy ctx primitive left step (runPrefix first program other).run other ↔ _
    rw [copied]
  change (law[|{other | (runPrefix later program other).run = late}]) {other | p other ∧ q other} ≤
    rate right * (law[|{other | (runPrefix later program other).run = late}]) {other | p other}
  let replay := OracleProgram.prefix_replay later program
  rw [NativeShakeProjection.conditional_event_congr replay world
    (fun other => p other ∧ q other) (fun other => pFixed other ∧ qFixed other) (by
      intro other same
      apply and_congr (freeze other same)
      change event dummy ctx primitive right step (runPrefix later program other).run other ↔ _
      rw [same]),
    NativeShakeProjection.conditional_event_congr replay world p pFixed freeze]
  change (law[|{other | (runPrefix later program other).run = late}])
      {other | event dummy ctx primitive left step early other ∧ event dummy ctx primitive right step late other} ≤
    rate right * (law[|{other | (runPrefix later program other).run = late}]) {other | event dummy ctx primitive left step early other}
  cases lsel : SingleOpeningProfileColumnExposure.select ctx step early with
  | none => simp [event, lsel]
  | some lview =>
    cases rsel : SingleOpeningProfileColumnExposure.select ctx step late with
    | none => simp [event, rsel]
    | some rview =>
      cases lfound : SingleOpeningFirstFieldSource.recover dummy early.2 lview.field with
      | none => simp [event, lsel, lfound]
      | some lsource =>
        cases rfound : SingleOpeningFirstFieldSource.recover dummy late.2 rview.field with
        | none => simp [event, rsel, rfound]
        | some rsource =>
          obtain ⟨lkey, lread, lparsed, _, _, _, _, _⟩ :=
            SingleOpeningProfileColumnExposure.selected_link ctx step early lview lsel
          obtain ⟨rkey, rread, rparsed, _, _, power, count, _⟩ :=
            SingleOpeningProfileColumnExposure.selected_link ctx step late rview rsel
          have distinct : lkey ≠ rkey := by
            intro same
            subst rkey
            obtain ⟨one, oneAt⟩ := ProgramStreamReadCoverage.first program world first lkey lread
            obtain ⟨two, twoAt⟩ := ProgramStreamReadCoverage.first program world later lkey rread
            exact (Nat.ne_of_lt ordered) (oneAt.symm.trans ((one.position_unique two).trans twoAt))
          simpa only [event, lsel, rsel, lfound, rfound] using other_opening_eventual_product replay step world
            lkey rkey lview rview lparsed rparsed distinct rread ctx.transcript.profile _ _ left right
            (nativeHits dummy ctx primitive lview lsource) (nativeHits dummy ctx primitive rview rsource)
            power size ((congrArg Fin.val count).trans quota)

theorem ordered_pair_product_budget {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first left right cap : ℕ)
    (eligible : ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ current, (∑' offset, {other | eligible offset (runPrefix (first + offset + 1) program other).run}.indicator
      (fun _ => (1 : ENNReal)) current) ≤ cap)
    (world : World) :
    (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
      {other | ∃ offset, eligible offset (runPrefix (first + offset + 1) program other).run ∧
        event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix (first + offset + 1) program other).run other}
      ≤ (cap : ENNReal) * (rate left * rate right) := by
  classical
  let later := fun offset => runPrefix (first + offset + 1) program
  let firstEvent := {current | event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program current).run current}
  let second := fun offset => {current | event dummy ctx primitive right OracleProgramMachine.step (later offset current).run current}
  let admitted := fun offset => {current | eligible offset (later offset current).run}
  let both := fun offset => admitted offset ∩ (firstEvent ∩ second offset)
  have earlierExists (offset : ℕ) : ∃ project : Packet (Program A) A → Packet (Program A) A, ∀ current,
      project (later offset current).run = (runPrefix first program current).run :=
    OraclePrefixTrace.packet_projection program first (first + offset + 1) (by omega)
  choose project projects using earlierExists
  let replay := fun offset => OracleProgram.prefix_replay (first + offset + 1) program
  have firstMeasurable := event_measurable program dummy ctx primitive left first
  have eligibleMeasurable (offset : ℕ) : MeasurableSet (admitted offset) :=
    OracleExecutionLaw.event_measurable (replay offset) (eligible offset)
  have measurable (offset : ℕ) : MeasurableSet (both offset) :=
    (eligibleMeasurable offset).inter
      (firstMeasurable.inter (event_measurable program dummy ctx primitive right (first + offset + 1)))
  have bound (offset : ℕ) (current : World) :
      (law[|{other | (later offset other).run = (later offset current).run}]) (both offset) ≤
        rate right * (law[|{other | (later offset other).run = (later offset current).run}])
          (firstEvent ∩ admitted offset) := by
    have freeze (other : World) (same : (later offset other).run = (later offset current).run) :
        (other ∈ admitted offset) ↔ current ∈ admitted offset := by
      change eligible offset (later offset other).run ↔ eligible offset (later offset current).run
      rw [same]
    change (law[|{other | (later offset other).run = (later offset current).run}])
        {other | other ∈ admitted offset ∧ other ∈ firstEvent ∧ other ∈ second offset} ≤
      rate right * (law[|{other | (later offset other).run = (later offset current).run}])
        {other | other ∈ firstEvent ∧ other ∈ admitted offset}
    rw [NativeShakeProjection.conditional_event_congr (replay offset) current
      (fun other => other ∈ admitted offset ∧ other ∈ firstEvent ∧ other ∈ second offset)
      (fun other => current ∈ admitted offset ∧ other ∈ firstEvent ∧ other ∈ second offset)
      (fun other same => and_congr_left' (freeze other same)),
      NativeShakeProjection.conditional_event_congr (replay offset) current
      (fun other => other ∈ firstEvent ∧ other ∈ admitted offset)
      (fun other => other ∈ firstEvent ∧ current ∈ admitted offset)
      (fun other same => and_congr_right' (freeze other same))]
    by_cases active : current ∈ admitted offset
    · simp only [active, true_and, and_true]
      exact ordered_pair_conditional program dummy ctx primitive size quota first (first + offset + 1) left right (by omega) current
    · simp [active]
  have averaged := OracleHistoryComposition.refinement_union_mul_le (OracleProgram.prefix_replay first program)
    replay project projects world firstEvent firstMeasurable admitted both eligibleMeasurable measurable (rate right)
    (cap : ENNReal) bounded bound
  have early := conditional_score program dummy ctx primitive left size quota first world
  have earlyRate : score ctx left (runPrefix first program world).run ≤ rate left := by
    unfold score
    cases SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (runPrefix first program world).run <;> simp
  rw [show {other | ∃ offset, eligible offset (runPrefix (first + offset + 1) program other).run ∧
        event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix (first + offset + 1) program other).run other} =
      ⋃ offset, both offset by ext other; simp [both, admitted, firstEvent, second, later]]
  calc
    _ ≤ _ := averaged
    _ ≤ (rate right * (cap : ENNReal)) * rate left := mul_le_mul' le_rfl (early.trans earlyRate)
    _ = (cap : ENNReal) * (rate left * rate right) := by ac_rfl

theorem ordered_pair_budget {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first left right cap : ℕ) (total : left + right ≤ 39)
    (eligible : ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ current, (∑' offset, {other | eligible offset (runPrefix (first + offset + 1) program other).run}.indicator
      (fun _ => (1 : ENNReal)) current) ≤ cap)
    (world : World) :
    (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
      {other | ∃ offset, eligible offset (runPrefix (first + offset + 1) program other).run ∧
        event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix (first + offset + 1) program other).run other}
      ≤ (cap : ENNReal) * ((1 : ENNReal)/2^183) := by
  exact (ordered_pair_product_budget program dummy ctx primitive size quota first left right cap eligible bounded world).trans
    (mul_le_mul' le_rfl (FinalSourceNoNearbyPair.confined_pair_rate left right total))

/-- The later read may be selected adaptively. Its eligibility is tested on
its own selecting packet and the count is bounded in each execution. -/
theorem covered_pair_budget {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (first left right cap : ℕ) (total : left + right ≤ 39)
    (eligible : ℕ → Packet (Program A) A → Prop)
    (bounded : ∀ current, (∑' offset, {other | eligible offset (runPrefix (first + offset) program other).run}.indicator
      (fun _ => (1 : ENNReal)) current) ≤ cap)
    (world : World) :
    (law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}])
      {other | ∃ offset, eligible offset (runPrefix (first + offset) program other).run ∧
        CoveredConfinement dummy ctx primitive left (runPrefix first program other).run
          (runPrefix (first + offset) program other).run.2 other ∧
        event dummy ctx primitive right OracleProgramMachine.step (runPrefix (first + offset) program other).run other}
      ≤ (cap : ENNReal) * ((1 : ENNReal)/2^183) := by
  classical
  let firstReplay := OracleProgram.prefix_replay first program
  let tail := fun offset current => (runPrefix (first + offset) program current).run
  let posterior := law[|{other | (runPrefix first program other).run = (runPrefix first program world).run}]
  let early := {other | event dummy ctx primitive left OracleProgramMachine.step (runPrefix first program other).run other}
  let second := fun offset => {other | event dummy ctx primitive right OracleProgramMachine.step (tail offset other) other}
  let marked := fun offset (packet : Packet (Program A) A) =>
    eligible offset packet ∧ ∃ source : World, tail offset source = packet ∧
      CoveredConfinement dummy ctx primitive left (runPrefix first program source).run packet.2 source
  let selected := fun offset => {current | marked offset (tail offset current)}
  let charge := fun offset => (selected offset).indicator (fun _ => rate right)
  have certified (offset : ℕ) (current : World) (present : current ∈ selected offset) : current ∈ early := by
    obtain ⟨_, source, same, covered⟩ := present
    obtain ⟨project, refines⟩ := OraclePrefixTrace.packet_projection program first (first + offset) (by omega)
    have firstSame : (runPrefix first program source).run = (runPrefix first program current).run :=
      (refines source).symm.trans ((congrArg project same).trans (refines current))
    have truthful := (OracleProgram.prefix_replay (first + offset) program).truthful source
    change (runPrefix (first + offset) program source).run = (runPrefix (first + offset) program current).run at same
    rw [same] at truthful
    rw [firstSame] at covered
    exact covered_confinement_replay dummy ctx primitive left _ _ source current covered truthful
      ((OracleProgram.prefix_replay (first + offset) program).truthful current)
  have localRate (limit position : ℕ) (current : World) :
      (law[|{other | (runPrefix position program other).run = (runPrefix position program current).run}])
        {other | event dummy ctx primitive limit OracleProgramMachine.step (runPrefix position program other).run other}
      ≤ rate limit := by
    apply (conditional_score program dummy ctx primitive limit size quota position current).trans
    unfold score
    cases SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step (runPrefix position program current).run <;> simp
  have byOffset (offset : ℕ) :
      posterior (selected offset ∩ second offset) ≤ ∫⁻ current, charge offset current ∂posterior := by
    obtain ⟨project, refines⟩ := OraclePrefixTrace.packet_projection program first (first + offset) (by omega)
    exact OracleHistoryComposition.recorded_inter_score firstReplay (OracleProgram.prefix_replay (first + offset) program)
      project refines world (marked offset) (second offset)
      (event_measurable program dummy ctx primitive right (first + offset))
      (rate right) (fun current _ => localRate right (first + offset) current)
  have pointwise (current : World) :
      (∑' offset, charge offset current) ≤ early.indicator (fun _ => (cap : ENNReal) * rate right) current := by
    by_cases yes : current ∈ early
    · rw [Set.indicator_of_mem yes]
      calc
        _ ≤ ∑' offset, ({other | eligible offset (tail offset other)}.indicator (fun _ => (1 : ENNReal)) current) *
            rate right := by
          apply ENNReal.tsum_le_tsum
          intro offset
          by_cases counted : current ∈ selected offset
          · have fits : current ∈ {other | eligible offset (tail offset other)} := counted.1
            simp only [charge, Set.indicator_of_mem counted, Set.indicator_of_mem fits, one_mul, le_refl]
          · simp only [charge, Set.indicator_of_notMem counted, zero_le]
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_right]
          exact mul_le_mul' (bounded current) le_rfl
    · rw [Set.indicator_of_notMem yes]
      have empty (offset : ℕ) : current ∉ selected offset := fun member => yes (certified offset current member)
      simp only [charge, Set.indicator_of_notMem (empty _), tsum_zero, le_refl]
  have source :
      {other | ∃ offset, eligible offset (tail offset other) ∧
        CoveredConfinement dummy ctx primitive left (runPrefix first program other).run (tail offset other).2 other ∧
        other ∈ second offset} ⊆ ⋃ offset, selected offset ∩ second offset := by
    rintro other ⟨offset, eligibleAt, covered, later⟩
    exact Set.mem_iUnion.mpr ⟨offset, ⟨eligibleAt, other, rfl, covered⟩, later⟩
  calc
    _ ≤ posterior (⋃ offset, selected offset ∩ second offset) := measure_mono source
    _ ≤ ∑' offset, posterior (selected offset ∩ second offset) := measure_iUnion_le _
    _ ≤ ∑' offset, ∫⁻ current, charge offset current ∂posterior := ENNReal.tsum_le_tsum byOffset
    _ = ∫⁻ current, ∑' offset, charge offset current ∂posterior := by
      rw [lintegral_tsum]
      intro offset
      exact ((measurable_const.indicator (OracleExecutionLaw.event_measurable
        (OracleProgram.prefix_replay (first + offset) program) (marked offset)))).aemeasurable
    _ ≤ ∫⁻ current, early.indicator (fun _ => (cap : ENNReal) * rate right) current ∂posterior :=
      lintegral_mono pointwise
    _ = ((cap : ENNReal) * rate right) * posterior early := lintegral_indicator_const
      (event_measurable program dummy ctx primitive left first) _
    _ ≤ ((cap : ENNReal) * rate right) * rate left := mul_le_mul' le_rfl (localRate left first world)
    _ = (cap : ENNReal) * (rate left * rate right) := by ac_rfl
    _ ≤ _ := mul_le_mul' le_rfl (FinalSourceNoNearbyPair.confined_pair_rate left right total)

theorem lifetime_score {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | Failure dummy ctx primitive program world limit} ≤
      ∫⁻ world, ∑' position, score ctx limit (runPrefix position program world).run ∂law := by
  let step := OracleProgramMachine.step (A := A)
  have union : {world | Failure dummy ctx primitive program world limit} =
      ⋃ position, {world | event dummy ctx primitive limit step (runPrefix position program world).run world} := by
    ext world
    simp only [Failure, step, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [union]
  calc
    _ ≤ ∑' position, law {world | event dummy ctx primitive limit step (runPrefix position program world).run world} := measure_iUnion_le _
    _ ≤ ∑' position : ℕ, ∫⁻ world, score ctx limit (runPrefix position program world).run ∂law :=
      ENNReal.tsum_le_tsum (fun position => OracleFiberOuterBound.score_bound
        (OracleProgram.prefix_replay position program) _ (score ctx limit) (conditional_score program dummy ctx primitive limit size quota position))
    _ = ∫⁻ world, ∑' position : ℕ, score ctx limit (runPrefix position program world).run ∂law :=
      (lintegral_tsum (fun position =>
        (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) (score ctx limit)).aemeasurable)).symm

theorem lifetime_at {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (limit : ℕ) (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | Failure dummy ctx primitive program world limit} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * (rate limit) ∂law := by
  apply (lifetime_score program dummy ctx primitive limit size quota).trans
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world (score ctx limit) (rate limit)
  · intro packet
    cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet <;>
      simp [score, selected]
  · intro packet none
    simp [score, SingleOpeningProfileColumnExposure.select, CausalStreamExposure.firstRead, none]


theorem rate_le (limit exponent : ℕ) (bound : ((limit : NNReal)/32)^128 ≤ 1/2^exponent) :
    rate limit ≤ (1 : ENNReal)/2^exponent := by
  simpa only [rate, ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^exponent ≠ 0),
    ENNReal.coe_one, ENNReal.coe_ofNat, ENNReal.coe_natCast] using ENNReal.coe_le_coe.mpr bound

theorem quoted_opening_nine_rate (unseen : ℕ) (enough : 9 ≤ unseen) :
    rate 23 * ((1 : ENNReal) / 256^unseen) ≤ (1 : ENNReal) / 2^132 := by
  have confinedRate : rate 23 ≤ (1 : ENNReal) / 2^60 := by
    apply rate_le
    rw [← NNReal.coe_le_coe]
    norm_num
  have comparison : (256 : ENNReal)^9 ≤ (256 : ENNReal)^unseen :=
    pow_le_pow_right' (by norm_num) enough
  have quoteRate : (1 : ENNReal) / 256^unseen ≤ 1 / 256^9 :=
    ENNReal.div_le_div_left comparison 1
  refine (mul_le_mul' confinedRate quoteRate).trans_eq ?_
  have exactRate : ((1 : NNReal) / 2^60) * (1 / 256^9) = 1 / 2^132 := by
    apply NNReal.coe_injective
    norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by positivity : (2 : NNReal)^60 ≠ 0),
    ENNReal.coe_div (by positivity : (256 : NNReal)^9 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^132 ≠ 0)]
    using congrArg ENNReal.ofNNReal exactRate

theorem quoted_opening_eight_rate (unseen : ℕ) (enough : 8 ≤ unseen) :
    rate 23 * ((1 : ENNReal) / 256^unseen) ≤ (1 : ENNReal) / 2^124 := by
  have confinedRate : rate 23 ≤ (1 : ENNReal) / 2^60 := by
    apply rate_le
    rw [← NNReal.coe_le_coe]
    norm_num
  have comparison : (256 : ENNReal)^8 ≤ (256 : ENNReal)^unseen :=
    pow_le_pow_right' (by norm_num) enough
  have quoteRate : (1 : ENNReal) / 256^unseen ≤ 1 / 256^8 :=
    ENNReal.div_le_div_left comparison 1
  refine (mul_le_mul' confinedRate quoteRate).trans_eq ?_
  have exactRate : ((1 : NNReal) / 2^60) * (1 / 256^8) = 1 / 2^124 := by
    apply NNReal.coe_injective
    norm_num
  simpa only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat,
    ENNReal.coe_div (by positivity : (2 : NNReal)^60 ≠ 0),
    ENNReal.coe_div (by positivity : (256 : NNReal)^8 ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^124 ≠ 0)]
    using congrArg ENNReal.ofNNReal exactRate

def JointQuoteEvent {A : Type} (ancestor : Input → Option Input) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters) (packet : Packet (Program A) A) (world : World) (minimum : ℕ := 9) (limit : ℕ := 23) : Prop :=
  match NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum with
  | none => False
  | some (earlier, target) =>
    match SingleOpeningChallengeLink.parse earlier with
    | none => False
    | some decoded =>
      decoded.column.index.count.val = 128 ∧
      CausalStreamExposure.firstRead OracleProgramMachine.step packet ≠ some earlier ∧
      InputIndexedOracle.block world earlier 0 1024 = target ∧
      event dummy ctx primitive limit OracleProgramMachine.step packet world

theorem joint_quote_conditional_limit {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (minimum limit : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate limit * ((1 : ENNReal) / 256^unseen) ≤ loss)
    (position : ℕ) (world : World) :
    let packet := (runPrefix position program world).run
    (law[|{other | (runPrefix position program other).run = packet}])
      {other | JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program other).run other minimum limit} ≤
      (NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum).elim 0 (fun _ => loss) := by
  dsimp only
  let replay := OracleProgram.prefix_replay position program
  let packet := (runPrefix position program world).run
  rw [NativeShakeProjection.conditional_event_congr replay world
    (fun other => JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program other).run other minimum limit)
    (fun other => JointQuoteEvent ancestor dummy ctx primitive packet other minimum limit) (by intro other same; rw [same])]
  change _ ≤ (NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum).elim 0 _
  cases quote : NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum with
  | none => simp [JointQuoteEvent, quote]
  | some result =>
    obtain ⟨earlier, target⟩ := result
    cases parsed : SingleOpeningChallengeLink.parse earlier with
    | none => simp [JointQuoteEvent, quote, parsed]
    | some left =>
      by_cases count : left.column.index.count.val = 128
      · by_cases apart : CausalStreamExposure.firstRead OracleProgramMachine.step packet ≠ some earlier
        · cases selected : SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step packet with
          | none => simp [JointQuoteEvent, quote, parsed, event, selected]
          | some right =>
            cases recoveredAt : SingleOpeningFirstFieldSource.recover dummy packet.2 right.field with
            | none => simp [JointQuoteEvent, quote, parsed, event, selected, recoveredAt]
            | some source =>
              obtain ⟨later, firstRead, rightParsed, _, _, power, countRight, _⟩ :=
                SingleOpeningProfileColumnExposure.selected_link ctx OracleProgramMachine.step packet right selected
              have distinct : earlier ≠ later := by
                intro equal
                exact apart (firstRead.trans (congrArg some equal.symm))
              simp only [JointQuoteEvent, quote, parsed, count, true_and, event, selected, recoveredAt,
                Option.elim_some]
              apply (measure_mono (fun _ member => member.2)).trans
              exact (quoted_opening_product replay OracleProgramMachine.step world earlier later left right parsed rightParsed
                distinct firstRead ctx.transcript.profile _ count target power size ((congrArg Fin.val countRight).trans quota)
                limit (nativeHits dummy ctx primitive right source)).trans
                (calibrated _ (NativeFinalBackwardQuote.selectPartialQuote_unseen ancestor packet earlier target minimum quote))
        · simp [JointQuoteEvent, quote, parsed, apart]
      · simp [JointQuoteEvent, quote, parsed, count]

theorem joint_quote_conditional {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128)
    (minimum : ℕ) (loss : ENNReal)
    (calibrated : ∀ unseen, minimum ≤ unseen → rate 23 * ((1 : ENNReal) / 256^unseen) ≤ loss)
    (position : ℕ) (world : World) :
    let packet := (runPrefix position program world).run
    (law[|{other | (runPrefix position program other).run = packet}])
      {other | JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program other).run other minimum} ≤
      (NativeFinalBackwardQuote.selectPartialQuote ancestor packet minimum).elim 0 (fun _ => loss) :=
  joint_quote_conditional_limit program ancestor dummy ctx primitive size quota minimum 23 loss
    calibrated position world

theorem joint_quote_lifetime {A : Type} (program : Program A) (ancestor : Input → Option Input)
    (dummy : Digest) (ctx : Context) (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | ∃ position, JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program world).run world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^132) ∂law := by
  let charge := fun (packet : Packet (Program A) A) =>
    (NativeFinalBackwardQuote.selectPartialQuote ancestor packet 9).elim 0 (fun _ => (1 : ENNReal)/2^132)
  rw [show {world | ∃ position, JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program world).run world} =
      ⋃ position, {world | JointQuoteEvent ancestor dummy ctx primitive (runPrefix position program world).run world} by
    ext world; simp]
  apply (measure_iUnion_le _).trans
  apply (ENNReal.tsum_le_tsum fun position => OracleFiberOuterBound.score_bound
    (OracleProgram.prefix_replay position program) _ charge
    (joint_quote_conditional program ancestor dummy ctx primitive size quota 9 _ quoted_opening_nine_rate position)).trans
  rw [← lintegral_tsum (fun position =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) charge).aemeasurable)]
  apply lintegral_mono
  intro world
  apply ProgramObservationClock.score_sum program world charge
  · intro packet
    unfold charge
    cases NativeFinalBackwardQuote.selectPartialQuote ancestor packet 9 <;> simp
  · intro packet absent
    simp [charge, NativeFinalBackwardQuote.selectPartialQuote, CausalStreamExposure.firstRead, absent]

theorem lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | Failure dummy ctx primitive program world} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^139) ∂law := by
  apply (lifetime_at program dummy ctx primitive 15 size quota).trans
  apply lintegral_mono
  intro world
  apply mul_le_mul' le_rfl (rate_le 15 139 ?_)
  rw [← NNReal.coe_le_coe]
  norm_num

private theorem collector_event_profile (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (decoded : View) (input : Input) (parsed : SingleOpeningChallengeLink.parse input = some decoded)
    (source : Log) (limit : ℕ) (first second : Digest) (fuel : ℕ) (world : World) :
    SingleOpeningFieldColumnLaw.event first fuel decoded (NativeGoldBlockCode.logSize ctx.parameters.code)
      (confined limit (nativeHits dummy ctx primitive decoded source)) world ↔
    SingleOpeningFieldColumnLaw.event second fuel decoded (NativeGoldBlockCode.logSize ctx.parameters.code)
      (confined limit (nativeHits dummy ctx primitive decoded source)) world := by
  have linked := SingleOpeningChallengeLink.parse_sound input decoded parsed first
  have firstInput := SingleOpeningColumnInputView.parse_sound input decoded.column linked.1 first
  have secondInput := SingleOpeningColumnInputView.parse_sound input decoded.column linked.1 second
  have draw := NativeIndexInputValues.input_congr (NativeGoldBlockCode.logSize ctx.parameters.code)
    (decoded.column.index.request first).transcript (decoded.column.index.request second).transcript
    decoded.column.index.label decoded.column.index.domain decoded.column.index.count firstInput.2.1
    (firstInput.1.trans secondInput.1.symm) world
  obtain ⟨remaining, values⟩ := NativeFinalEarlyReceipt.field_state_profile decoded.field first second fuel world
  let firstState := (SingleOpeningFieldColumnLaw.collected first fuel decoded world).1
  let secondState := (SingleOpeningFieldColumnLaw.collected second fuel decoded world).1
  have sameRemaining : firstState.remaining = secondState.remaining := remaining
  have sameValues : firstState.values = secondState.values := values
  have weights : SingleOpeningRecoveredMatrix.random ctx firstState = SingleOpeningRecoveredMatrix.random ctx secondState := by
    funext lane row
    simp only [SingleOpeningRecoveredMatrix.random, sameValues]
  have sameTest : confined (count := decoded.column.index.count.val) limit (nativeHits dummy ctx primitive decoded source) firstState =
      confined limit (nativeHits dummy ctx primitive decoded source) secondState := by
    funext ordered
    unfold confined nativeHits
    rw [sameRemaining, weights]
  unfold SingleOpeningFieldColumnLaw.event
  rw [draw]
  rw [sameTest]

theorem event_congr {A : Type} (packet : Packet (Program A) A) (world : World) (dummy : Digest)
    (left right : Context) (parameters : left.parameters = right.parameters)
    (leftPrimitive : GoldCommonSourceTable.Primitive left.parameters)
    (rightPrimitive : GoldCommonSourceTable.Primitive right.parameters) (limit : ℕ) :
    event dummy left leftPrimitive limit OracleProgramMachine.step packet world ↔
      event dummy right rightPrimitive limit OracleProgramMachine.step packet world := by
  have selects : SingleOpeningProfileColumnExposure.select left OracleProgramMachine.step packet =
      SingleOpeningProfileColumnExposure.select right OracleProgramMachine.step packet := by
    cases left
    cases right
    simp only at parameters
    cases parameters
    rfl
  cases selected : SingleOpeningProfileColumnExposure.select left OracleProgramMachine.step packet with
  | none =>
    simp only [event, ← selects, selected]
  | some decoded =>
    obtain ⟨input, _, parsed, _, _, _, _, _⟩ := SingleOpeningProfileColumnExposure.selected_link
      left OracleProgramMachine.step packet decoded selected
    simp only [event, ← selects, selected]
    cases found : SingleOpeningFirstFieldSource.recover dummy packet.2 decoded.field with
    | none => rfl
    | some source =>
      apply exists_congr
      intro fuel
      cases left
      cases right
      simp only at parameters
      cases parameters
      exact collector_event_profile dummy _ leftPrimitive decoded input parsed source limit _ _ fuel world

theorem failure_congr {A : Type} (program : Program A) (world : World) (dummy : Digest)
    (left right : Context) (parameters : left.parameters = right.parameters)
    (leftPrimitive : GoldCommonSourceTable.Primitive left.parameters)
    (rightPrimitive : GoldCommonSourceTable.Primitive right.parameters) (limit : ℕ := 15) :
    Failure dummy left leftPrimitive program world limit ↔ Failure dummy right rightPrimitive program world limit := by
  unfold Failure
  exact exists_congr fun position =>
    event_congr (runPrefix position program world).run world dummy left right parameters leftPrimitive rightPrimitive limit

theorem covered_confinement_congr {A : Type} (packet : Packet (Program A) A)
    (log : List NativeTranscript.Observation) (world : World) (dummy : Digest)
    (left right : Context) (parameters : left.parameters = right.parameters)
    (profile : left.transcript.profile = right.transcript.profile)
    (leftPrimitive : GoldCommonSourceTable.Primitive left.parameters)
    (rightPrimitive : GoldCommonSourceTable.Primitive right.parameters) (limit : ℕ) :
    CoveredConfinement dummy left leftPrimitive limit packet log world ↔
      CoveredConfinement dummy right rightPrimitive limit packet log world := by
  rcases left with ⟨ltables, lparameters, ⟨linput, lprofile⟩, lroot, lquery, lclaimed, lopening, lfuel⟩
  rcases right with ⟨rtables, rparameters, ⟨rinput, rprofile⟩, rroot, rquery, rclaimed, ropening, rfuel⟩
  change lparameters = rparameters at parameters
  change lprofile = rprofile at profile
  subst rparameters
  subst rprofile
  rfl


open NativeFinalPairedAvailability (AtCut AcceptedReceipt)

theorem known_reindex (dummy : Digest) (ctx : Context) (decoded : View) (source : Log)
    (bits : NativeGoldBlockCode.logSize ctx.parameters.code = 5)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (pos : Position ctx) :
    pos ∈ recovered dummy ctx decoded source ↔
      Fin.cast size pos ∈ NativeFinalFixedResponse.recovered dummy decoded source := by
  unfold recovered NativeFinalFixedResponse.recovered NativeFinalSparseSource.known knownAt
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_cast]
  have tag : Fin.ofNat 64 (NativeGoldBlockCode.logSize ctx.parameters.code) = (5 : Fin 64) := by
    rw [bits]
    rfl
  let present (height : Fin 64) : Prop :=
    let tag : NativeMerkleShapeFamily.Tag := (decoded.field.data.context, height)
    (NativeGoldRawAvailability.frozenPayload dummy NativeMerkleShapeFamily.height tag
      ⟨decoded.field.data.root, source⟩ (Fin.ofNat _ pos.val)).isSome = true
  exact Iff.of_eq (congrArg present tag)

theorem recovered_card_and_far {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (far : ¬ ∃ reference, NativeFinalFixedResponse.Near cut evidence.origin evidence.size reference) :
    (recovered dummy ctx cut.decoded cut.source).card =
        (NativeFinalFixedResponse.recovered dummy cut.decoded cut.source).card ∧
      NoNearby ctx evidence.origin.primitive (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source) := by
  classical
  have bits : NativeGoldBlockCode.logSize ctx.parameters.code = 5 := by
    unfold NativeGoldBlockCode.logSize
    rw [evidence.domain]
    decide +kernel
  let equiv := finCongr evidence.size
  have known := known_reindex dummy ctx cut.decoded cut.source bits evidence.size
  refine ⟨Finset.card_bijective equiv equiv.bijective known, ?_⟩
  intro found
  obtain ⟨reference, close⟩ := found
  let domain := GoldCommonSourceTable.domain ctx.parameters evidence.origin.primitive
  let smallDomain := NativeFinalFixedResponse.domain32 ctx evidence.origin.primitive evidence.size
  let raw := SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source
  let smallRaw := NativeFinalFixedResponse.word dummy ctx cut.decoded cut.source evidence.size
  let available := recovered dummy ctx cut.decoded cut.source
  let smallAvailable := NativeFinalFixedResponse.recovered dummy cut.decoded cut.source
  have equal : (ResponseCoefficients.sourceDiscrepancies domain available raw reference).card =
      (ResponseCoefficients.sourceDiscrepancies smallDomain smallAvailable smallRaw reference).card := by
    apply Finset.card_bijective equiv equiv.bijective
    intro pos
    simp only [ResponseCoefficients.sourceDiscrepancies, Finset.mem_filter]
    apply and_congr (known pos)
    apply exists_congr
    intro row
    change BlockEncoder.encode domain (reference row) pos ≠ raw pos row ↔
      BlockEncoder.encode domain (reference row) (equiv.symm (equiv pos)) ≠ raw (equiv.symm (equiv pos)) row
    rw [equiv.symm_apply_apply]
  have closeSmall : (ResponseCoefficients.sourceDiscrepancies smallDomain smallAvailable smallRaw reference).card ≤ 8 :=
    equal ▸ close
  let foundSmall : ∃ coeff, (ResponseCoefficients.sourceDiscrepancies smallDomain smallAvailable smallRaw coeff).card ≤ 8 :=
    ⟨reference, closeSmall⟩
  apply far
  refine ⟨Classical.choose foundSmall, ?_⟩
  change ResponseCoefficients.nearbySource smallDomain smallAvailable smallRaw 8 = _
  unfold ResponseCoefficients.nearbySource
  rw [dite_eq_left foundSmall]

theorem accepted_draws_matching {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    ∃ draw : Fin ctx.parameters.queries.val → Position ctx,
      NativeGoldPcsDraws.typed (NativeGoldBlockCode.logSize ctx.parameters.code) ctx.parameters.queries.val evidence.sample.draws = some draw ∧
      ∀ i, draw i ∈ nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state := by
  let decoded := cut.decoded
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
    ((run program world).run.2.drop cut.read.position) decoded.field cut.source cut.frozen
  rw [cut.read.history, List.take_append_drop] at retained
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := evidence.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin ctx evidence.choose evidence.fuel evidence.memory world
    evidence.work completion executed).prepared
  have parsed := (congrArg SingleOpeningChallengeLink.parse evidence.keyEq).trans cut.parsed
  obtain ⟨draw, typed, ordered, checks⟩ := SingleOpeningSelectedChecks.recovered_checks dummy evidence.receipt evidence.origin
    evidence.choose evidence.fuel evidence.memory (run program world).run.2 decoded cut.source retained evidence.accepted
    ((OracleProgram.run_replay program).truthful world) safe frames parent valid fits evidence.responseFits parsed
  have data := SingleOpeningPreparedChallenge.parsed_origin evidence.receipt prepared frames parent valid fits evidence.responseFits decoded parsed
  have collected : (SingleOpeningFieldColumnLaw.collected ctx.transcript.profile ctx.fieldFuel decoded world).1 = evidence.receipt.state :=
    data.2.2.1
  rw [collected] at checks
  have bits : NativeGoldBlockCode.logSize ctx.parameters.code = 5 := by
    unfold NativeGoldBlockCode.logSize
    rw [evidence.domain]
    decide +kernel
  have shape := NativeIndexRequest.accepted_shape _ _ _ _ world evidence.sample evidence.receipt.column_request
  obtain ⟨native, nativeTyped⟩ := NativeGoldPcsDraws.typed_complete 5 128 evidence.sample.draws (shape.1.trans evidence.quota)
    (by change ∀ value ∈ evidence.sample.draws, value < 32; rw [← evidence.domain]; exact shape.2.2.2.2.1)
  have raw := NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt ctx world evidence.receipt evidence.domain evidence.quota native nativeTyped
  have keyDraw := (congrArg (fun key => NativeFinalColumnOverlapLifetime.nativeDraw key world) evidence.keyEq).symm.trans raw
  rw [← NativeGoldPcsDraws.typed_values 5 128 evidence.sample.draws native nativeTyped] at ordered
  have inside (index : Fin ctx.parameters.queries.val) : draw index ∈ recovered dummy ctx decoded cut.source := by
    apply (known_reindex dummy ctx decoded cut.source bits evidence.size _).mpr
    have bound : index.val < 128 := by rw [← evidence.quota]; exact index.isLt
    let original : Fin 128 := ⟨index.val, bound⟩
    have values := congrArg (fun values : List ℕ => values[index.val]?) ordered
    simp only [List.getElem?_map, List.getElem?_ofFn, dite_eq_left index.isLt, dite_eq_left bound, Option.map_some] at values
    have same : Fin.cast evidence.size (draw index) = native original := Fin.ext (Option.some.inj values)
    rw [same, ← keyDraw]
    exact cut.inside original
  refine ⟨draw, typed, fun index => ?_⟩
  unfold nativeHits matching
  apply Finset.mem_filter.mpr
  exact ⟨inside index, fun lane => (checks (.inl lane) index).symm⟩

theorem view_draws_matching {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world evidence.work (run program world).run.2 evidence.origin)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    ∀ i, view.draw i ∈ nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state := by
  obtain ⟨receipt⟩ := SingleOpeningSamplingReceipt.ofSampled ctx world evidence.work view.sample view.sampled
  have same := (NativeGoldPcsColumns.Outcome.columns.inj (receipt.columns.symm.trans evidence.receipt.columns)).2.2.2
  obtain ⟨draw, typed, fits⟩ := accepted_draws_matching cut evidence safe
  have read := view.typed
  rw [same, typed] at read
  rw [← Option.some.inj read]
  exact fits

theorem accepted_matching_witness {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (limit : ℕ) (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    SingleOpeningProfileColumnExposure.select ctx OracleProgramMachine.step
        (runPrefix cut.read.position program world).run = some cut.decoded ∧
      SingleOpeningFieldColumnLaw.event ctx.transcript.profile ctx.fieldFuel cut.decoded
        (NativeGoldBlockCode.logSize ctx.parameters.code)
        (confined limit (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source)) world := by
  obtain ⟨draw, typed, inside⟩ := accepted_draws_matching cut evidence safe
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := evidence.accepted
  have prepared := (NativeGoldPcsProgram.completed_origin ctx evidence.choose evidence.fuel evidence.memory world
    evidence.work completion executed).prepared
  have parsed := (congrArg SingleOpeningChallengeLink.parse evidence.keyEq).trans cut.parsed
  have data := SingleOpeningPreparedChallenge.parsed_origin evidence.receipt prepared frames parent valid fits evidence.responseFits cut.decoded parsed
  have collected : (SingleOpeningFieldColumnLaw.collected ctx.transcript.profile ctx.fieldFuel cut.decoded world).1 = evidence.receipt.state :=
    data.2.2.1
  have count := data.2.2.2.2.2.2.2.2.2.2.1
  have selected := SingleOpeningProfileColumnNative.selected_native evidence.receipt prepared frames parent valid fits evidence.responseFits
    cut.decoded parsed evidence.origin OracleProgramMachine.step (runPrefix cut.read.position program world).run
    (cut.read.selected.trans (congrArg some evidence.keyEq.symm))
  have sampled := SingleOpeningParsedDraws.values_typed evidence.receipt prepared frames parent valid fits evidence.responseFits cut.decoded parsed
  refine ⟨selected, ?_⟩
  unfold SingleOpeningFieldColumnLaw.event
  rw [count] at sampled ⊢
  rw [sampled, typed]
  simp only [Option.elim_some, collected]
  exact ⟨SingleOpeningFieldProximityCoverage.complete evidence.receipt, small, inside⟩

theorem accepted_matching_event {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (limit : ℕ) (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    event dummy ctx evidence.origin.primitive limit OracleProgramMachine.step
      (runPrefix cut.read.position program world).run world := by
  obtain ⟨selected, tested⟩ := accepted_matching_witness cut evidence limit small safe
  unfold event
  rw [selected]
  dsimp only
  rw [show SingleOpeningFirstFieldSource.recover dummy (runPrefix cut.read.position program world).run.2 cut.decoded.field =
    some cut.source from cut.frozen]
  exact ⟨ctx.fieldFuel, tested⟩

theorem accepted_matching_at {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (limit : ℕ) (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    Failure dummy ctx evidence.origin.primitive program world limit := by
  exact ⟨cut.read.position, accepted_matching_event cut evidence limit small safe⟩

theorem accepted_matching_covered {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (limit : ℕ) (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (log : List NativeTranscript.Observation)
    (field : ObservationReplay.footprint
      (SingleOpeningFieldColumnLaw.collected ctx.transcript.profile ctx.fieldFuel cut.decoded world).2 ⊆
        ObservationReplay.footprint log)
    (columns : ObservationReplay.footprint
      (run (NativeIndexRequest.request (cut.decoded.column.index.request ctx.transcript.profile).transcript
        cut.decoded.column.index.label cut.decoded.column.index.domain cut.decoded.column.index.count) world).run.2 ⊆
          ObservationReplay.footprint log)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    CoveredConfinement dummy ctx evidence.origin.primitive limit
      (runPrefix cut.read.position program world).run log world := by
  obtain ⟨selected, tested⟩ := accepted_matching_witness cut evidence limit small safe
  exact ⟨cut.decoded, cut.source, ctx.fieldFuel, selected, cut.frozen, field, columns, tested⟩

theorem accepted_matching_covered_of_log {A Memory : Type} {program : Program A} {world : World}
    {dummy : Digest} {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (limit : ℕ) (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ limit)
    (log : List NativeTranscript.Observation)
    (retained : (run (NativeGoldPcsProgram.program ctx evidence.choose evidence.fuel evidence.memory) world).run.2.Sublist log)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    CoveredConfinement dummy ctx evidence.origin.primitive limit (runPrefix cut.read.position program world).run log world := by
  obtain ⟨⟨frames, parent, valid, fits⟩, completion, _, executed, _, _⟩ := evidence.accepted
  let origin := NativeGoldPcsProgram.completed_origin ctx evidence.choose evidence.fuel evidence.memory world
    evidence.work completion executed
  let description := NativeGoldBlockCode.description
  have parsed := (congrArg SingleOpeningChallengeLink.parse evidence.keyEq).trans cut.parsed
  have data := SingleOpeningPreparedChallenge.parsed_origin evidence.receipt origin.prepared frames parent valid fits
    evidence.responseFits cut.decoded parsed
  have trace := origin.log
  rw [NativeGoldPcsExecution.Context.prefix, NativeGoldPcsWorkers.run_protocol,
    NativeGoldPcsEncoding.run_protocol] at trace
  obtain ⟨next, prior, columnsLog⟩ := NativeGoldPcsColumns.columns_observations description ctx.parameters ctx.transcript
    ctx.root ctx.query ctx.claimed ctx.opening ctx.fieldFuel world evidence.work.geometry evidence.receipt.state
    evidence.work.structured evidence.sample evidence.receipt.columns
  have nextEq := (NativeFieldVector.Status.finished.inj
    (NativeGoldPcsPrelude.Outcome.sampling.inj (prior.symm.trans evidence.receipt.prelude)).2).2
  subst next
  have preludeLog := NativeGoldPcsPrelude.sampling_log description ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed ctx.opening ctx.fieldFuel world evidence.work.geometry _ evidence.receipt.bound
    evidence.receipt.prelude evidence.receipt.binding
  let prelude := NativeGoldPcsPrelude.protocol description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel
  let opening := NativeGoldPcsColumns.protocol description ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed
    ctx.opening ctx.fieldFuel
  change (run (NativeGoldPcsProgram.program ctx evidence.choose evidence.fuel evidence.memory) world).run.2 =
    (run opening world).run.2 ++ _ at trace
  have preludeIn : (run prelude world).run.2.Sublist log := by
    rw [trace, columnsLog] at retained
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_left _ _)).trans retained
  have columnsIn : (run (NativeIndexRequest.request
      (cut.decoded.column.index.request ctx.transcript.profile).transcript cut.decoded.column.index.label
      cut.decoded.column.index.domain cut.decoded.column.index.count) world).run.2.Sublist log := by
    have columnParse := (SingleOpeningChallengeLink.parse_sound key cut.decoded cut.parsed ctx.transcript.profile).1
    obtain ⟨view, indexParsed, read⟩ := Option.bind_eq_some_iff.mp columnParse
    have same := (SingleOpeningColumnInputView.readIndex_sound view cut.decoded.column read).1
    subst view
    have inputEq := (NativeIndexInputView.parse_sound key cut.decoded.column.index indexParsed ctx.transcript.profile).1
    have checked := (NativeIndexInputView.parse_sound key cut.decoded.column.index indexParsed ctx.transcript.profile).2
    have indexLog := congrArg Prod.snd (NativeIndexRequest.run_request
      (cut.decoded.column.index.request ctx.transcript.profile).transcript cut.decoded.column.index.label
      cut.decoded.column.index.domain cut.decoded.column.index.count world checked)
    dsimp only at indexLog columnsLog
    change NativeTranscript.requestInput
      (NativeIndexRequest.prepare (cut.decoded.column.index.request ctx.transcript.profile).transcript
        cut.decoded.column.index.domain) cut.decoded.column.index.label
      (cut.decoded.column.index.count.val * 8) = key at inputEq
    rw [inputEq] at indexLog
    have keyEq : key = NativeTranscript.requestInput
        (NativeIndexRequest.prepare (NativeGoldPcsWire.bindResponses evidence.receipt.next ctx.opening.test ctx.opening.evaluation)
          ctx.parameters.code.blocks) NativeGoldPcsColumns.label (ctx.parameters.queries.val * 8) := by
      calc
        key = SingleOpeningColumnLaw.input evidence.receipt world := evidence.keyEq.symm
        _ = _ := by
          unfold SingleOpeningColumnLaw.input SingleOpeningColumnLaw.transcript
          rw [← evidence.receipt.finished_parent]
          rfl
    rw [indexLog, data.2.2.2.2.2.2.2.2.2.2.1, keyEq]
    rw [trace, columnsLog] at retained
    exact ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)).trans retained
  have fieldIn : (SingleOpeningFieldColumnLaw.collected ctx.transcript.profile ctx.fieldFuel cut.decoded world).2.Sublist log := by
    rw [preludeLog] at preludeIn
    have sampled := (List.sublist_append_right _ _).trans preludeIn
    rw [NativeGoldPcsPrelude.sample, NativePrimeRequest.request_eq_collector, NativeFieldVector.run_request] at sampled
    unfold SingleOpeningFieldColumnLaw.collected
    rw [data.1, data.2.1]
    exact ((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans sampled
  have footprint_mono (small large : List NativeTranscript.Observation) (included : small.Sublist large) :
      ObservationReplay.footprint small ⊆ ObservationReplay.footprint large := by
    intro coordinate member
    obtain ⟨entry, present, part⟩ := Finset.mem_biUnion.mp member
    exact Finset.mem_biUnion.mpr ⟨entry, List.mem_toFinset.mpr (included.subset (List.mem_toFinset.mp present)), part⟩
  exact accepted_matching_covered cut evidence limit small log (footprint_mono _ _ fieldIn) (footprint_mono _ _ columnsIn) safe

theorem accepted_small_matching {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (small : (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card ≤ 15)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    Failure dummy ctx evidence.origin.primitive program world :=
  accepted_matching_at cut evidence 15 small safe

theorem accepted_confined {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (available : (recovered dummy ctx cut.decoded cut.source).card ≤ 24)
    (far : NoNearby ctx evidence.origin.primitive (recovered dummy ctx cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source))
    (separated : ¬ matrixBad ctx evidence.origin.primitive (recovered dummy ctx cut.decoded cut.source)
      (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source)
      (SingleOpeningRecoveredMatrix.random ctx evidence.receipt.state))
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    FailureAt dummy ctx evidence.origin.primitive program world cut.read.position :=
  accepted_matching_event cut evidence 15
    (matching_card ctx evidence.origin.primitive _ _ _ _ messages available far separated) safe

theorem view_snapshot {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (view : SingleOpeningRectangularAcceptance.View dummy ctx world evidence.work (run program world).run.2 evidence.origin) :
    view.context = cut.decoded.field.data.context ∧ view.log = cut.source := by
  have retained := SingleOpeningFirstFieldSource.recover_append dummy (runPrefix cut.read.position program world).run.2
    ((run program world).run.2.drop cut.read.position) cut.decoded.field cut.source cut.frozen
  rw [cut.read.history, List.take_append_drop] at retained
  have owner := SourceHistoryOwnerLog.single_recovered dummy (run program world).run.2 cut.decoded.field
    (SingleOpeningFirstFieldSource.linked_field_parsed key cut.decoded cut.parsed) cut.source retained
  have root := (NativeGoldPcsOpeningChecks.prepared_parameters ctx.tables ctx.parameters ctx.transcript ctx.root ctx.query
    ctx.claimed ctx.opening ctx.fieldFuel world evidence.work view.prepared).2.2
  have viewOwner := SourceHistoryOwnerLog.of_snapshot dummy (run program world).run.2 view.context evidence.work.root
    0 view.log (view.snapshots 0)
  have context := Option.some.inj (view.hashed.symm.trans cut.contextAt)
  rw [context, root, ← cut.rootAt] at viewOwner
  have sameLog := viewOwner.symm.trans owner
  exact ⟨context, sameLog⟩

theorem native_separation_or_failure {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key) :
    NativeFinalMatrixSeparation.Failure dummy ctx evidence.origin.primitive program world ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
      ¬ matrixBad ctx evidence.origin.primitive (recovered dummy ctx cut.decoded cut.source)
        (SingleOpeningConcreteColumnFamily.source dummy ctx cut.decoded cut.source)
        (SingleOpeningRecoveredMatrix.random ctx evidence.receipt.state) := by
  rcases NativeFinalMatrixSeparation.separated_view_or_failure cut evidence with failed | family | ⟨view, separated⟩
  · exact Or.inl failed
  · exact Or.inr (Or.inl family)
  · obtain ⟨context, sameLog⟩ := view_snapshot cut evidence view
    rw [SingleOpeningSelectedWord.prepared_word dummy view.context ctx world evidence.work view.prepared evidence.origin view.log,
      SingleOpeningRecoveredMatrix.prepared_random evidence.receipt view.prepared, context, sameLog, ← cut.rootAt] at separated
    exact Or.inr (Or.inr separated)

theorem accepted_confined_or_matrix {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (messages : ctx.parameters.code.messageBlocks.val = 8)
    (available : (NativeFinalFixedResponse.recovered dummy cut.decoded cut.source).card ≤ 24)
    (far : ¬ ∃ reference, NativeFinalFixedResponse.Near cut evidence.origin evidence.size reference)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    FailureAt dummy ctx evidence.origin.primitive program world cut.read.position ∨
      NativeFinalMatrixSeparation.Failure dummy ctx evidence.origin.primitive program world ∨
      NativeRootFamilyLifetime.Bad dummy (run program world).run.2 := by
  rcases native_separation_or_failure cut evidence with failed | family | separated
  · exact Or.inr (Or.inl failed)
  · exact Or.inr (Or.inr family)
  · obtain ⟨count, noNearby⟩ := recovered_card_and_far cut evidence far
    exact Or.inl (accepted_confined cut evidence messages (by rw [count]; exact available) noNearby separated safe)

theorem large_native_hits_of_no_failure {A Memory : Type} {program : Program A} {world : World} {dummy : Digest}
    {ctx : Context} {key : Input} (cut : AtCut program dummy world ctx key)
    (evidence : AcceptedReceipt (Memory := Memory) program world ctx key)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2))
    (noFailure : ¬ Failure dummy ctx evidence.origin.primitive program world) :
    16 ≤ (nativeHits dummy ctx evidence.origin.primitive cut.decoded cut.source evidence.receipt.state).card := by
  by_contra! small
  exact noFailure (accepted_small_matching cut evidence (Nat.le_of_lt_succ small) safe)

theorem native_paired_matching {A LeftMemory RightMemory : Type} {program : Program A} {world : World} {dummy : Digest}
    {left right : Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (a : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (b : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (messages : left.parameters.code.messageBlocks.val = 8)
    (far : ¬ ∃ reference, NativeFinalFixedResponse.Near first a.origin a.size reference)
    (firstSeparated : ¬ matrixBad left a.origin.primitive (recovered dummy left first.decoded first.source)
      (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
      (SingleOpeningRecoveredMatrix.random left a.receipt.state))
    (secondSeparated : ¬ matrixBad right b.origin.primitive (recovered dummy right second.decoded second.source)
      (SingleOpeningConcreteColumnFamily.source dummy right second.decoded second.source)
      (SingleOpeningRecoveredMatrix.random right b.receipt.state))
    (firstEnough : 8 ≤ (nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state).card)
    (secondEnough : 8 ≤ (nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state).card) :
    let firstHits := nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state
    let secondHits := nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state
    let available := (recovered dummy left first.decoded first.source).card
    firstHits.card + 9 ≤ available ∧ secondHits.card + 9 ≤ available ∧
      (HEq firstHits secondHits ∨
        (firstHits.image Fin.val ∩ secondHits.image Fin.val).card ≤ 7 ∧
          firstHits.card + secondHits.card ≤ available + 7 ∧
          OnlyTwoLargeFits left a.origin.primitive (recovered dummy left first.decoded first.source)
              (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
              (firstHits.image Fin.val) (secondHits.image Fin.val)) := by
  obtain ⟨context, rootAt, source⟩ := NativeFinalPairedAvailability.shared_snapshot first second parameters root
  have noNearby := (recovered_card_and_far first a far).2
  clear far root
  cases left
  rename_i lt lp ls lr lq lc lo lf
  cases right
  rename_i rt rp rs rr rq rc ro rf
  simp only at parameters
  cases parameters
  let left : Context := ⟨lt, lp, ls, lr, lq, lc, lo, lf⟩
  let right : Context := ⟨rt, lp, rs, rr, rq, rc, ro, rf⟩
  have knownEq : recovered dummy right second.decoded second.source = recovered dummy left first.decoded first.source := by
    unfold recovered
    rw [← context, ← rootAt, ← source]
  have rawEq : SingleOpeningConcreteColumnFamily.source dummy right second.decoded second.source =
      SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source := by
    unfold SingleOpeningConcreteColumnFamily.source
    rw [← context, ← rootAt, ← source]
    rfl
  dsimp only [left, right] at knownEq rawEq
  unfold nativeHits at firstEnough secondEnough ⊢
  rw [knownEq, rawEq] at secondSeparated secondEnough ⊢
  rw [← messages] at firstEnough secondEnough
  obtain ⟨firstBound, secondBound, same | ⟨overlap, total, exhausted⟩⟩ :=
    paired_matching left a.origin.primitive _ _ _ _ _ _ messages noNearby firstSeparated secondSeparated firstEnough secondEnough
  · exact ⟨firstBound, secondBound, Or.inl (heq_of_eq same)⟩
  · refine ⟨firstBound, secondBound, Or.inr ⟨?_, total, exhausted⟩⟩
    rw [← Finset.image_inter _ _ Fin.val_injective, Finset.card_image_of_injective _ Fin.val_injective]
    exact overlap

/-- Unless an existing charged event occurs, each native matching set has
at least sixteen columns, and conflicting sets have total size at most 39. -/
theorem paired_support_or_failure {A LeftMemory RightMemory : Type} {program : Program A} {world : World} {dummy : Digest}
    {left right : Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (a : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (b : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : left.parameters = right.parameters) (root : left.root = right.root)
    (allocated : Context) (fixed : left.parameters = allocated.parameters)
    (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (messages : left.parameters.code.messageBlocks.val = 8)
    (far : ¬ ∃ reference, NativeFinalFixedResponse.Near first a.origin a.size reference)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    (FailureAt dummy allocated primitive program world first.read.position ∨
      FailureAt dummy allocated primitive program world second.read.position) ∨
    NativeFinalMatrixSeparation.Failure dummy allocated primitive program world ∨
    NativeRootFamilyLifetime.Bad dummy (run program world).run.2 ∨
    let firstHits := nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state
    let secondHits := nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state
    (16 ≤ firstHits.card ∧ firstHits.card ≤ 23) ∧ (16 ≤ secondHits.card ∧ secondHits.card ≤ 23) ∧
      (HEq firstHits secondHits ∨
        (firstHits.image Fin.val ∩ secondHits.image Fin.val).card ≤ 7 ∧
          firstHits.card + secondHits.card ≤ (recovered dummy left first.decoded first.source).card + 7 ∧
          firstHits.card + secondHits.card ≤ 39 ∧
          OnlyTwoLargeFits left a.origin.primitive (recovered dummy left first.decoded first.source)
              (SingleOpeningConcreteColumnFamily.source dummy left first.decoded first.source)
              (firstHits.image Fin.val) (secondHits.image Fin.val)) := by
  have rightFixed := parameters.symm.trans fixed
  by_cases firstLarge : 16 ≤ (nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state).card
  · by_cases secondLarge : 16 ≤ (nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state).card
    · refine Or.inr ?_
      rcases native_separation_or_failure first a with failure | family | firstSeparated
      · exact Or.inl ((NativeFinalMatrixSeparation.failure_congr program world dummy left allocated fixed
          a.origin.primitive primitive).mp failure)
      · exact Or.inr (Or.inl family)
      rcases native_separation_or_failure second b with failure | family | secondSeparated
      · exact Or.inl ((NativeFinalMatrixSeparation.failure_congr program world dummy right allocated rightFixed
          b.origin.primitive primitive).mp failure)
      · exact Or.inr (Or.inl family)
      have enoughFirst : 8 ≤ (nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state).card := by omega
      have enoughSecond : 8 ≤ (nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state).card := by omega
      obtain ⟨firstBound, secondBound, common⟩ := native_paired_matching first second a b parameters root messages far
        firstSeparated secondSeparated enoughFirst enoughSecond
      have available : (recovered dummy left first.decoded first.source).card ≤ 32 :=
        (Finset.card_le_univ _).trans_eq ((Fintype.card_fin _).trans a.size)
      exact Or.inr (Or.inr ⟨⟨firstLarge, by omega⟩, ⟨secondLarge, by omega⟩,
        common.imp_right (fun ⟨overlap, bound, exhausted⟩ =>
          ⟨overlap, bound, bound.trans (by omega), exhausted⟩)⟩)

    · exact Or.inl (Or.inr ((event_congr _ world dummy right allocated rightFixed b.origin.primitive primitive 15).mp
        (accepted_matching_event second b 15 (by omega) safe)))
  · exact Or.inl (Or.inl ((event_congr _ world dummy left allocated fixed a.origin.primitive primitive 15).mp
      (accepted_matching_event first a 15 (by omega) safe)))

/-- One of two matching sets with total size at most 39 fits within 19
positions. Both receipts use the same fixed test over the execution. -/
theorem conflicting_support_failure {A LeftMemory RightMemory : Type} {program : Program A} {world : World}
    {dummy : Digest} {left right : Context} {early late : Input}
    (first : AtCut program dummy world left early) (second : AtCut program dummy world right late)
    (a : AcceptedReceipt (Memory := LeftMemory) program world left early)
    (b : AcceptedReceipt (Memory := RightMemory) program world right late)
    (parameters : left.parameters = right.parameters) (allocated : Context) (fixed : left.parameters = allocated.parameters)
    (primitive : GoldCommonSourceTable.Primitive allocated.parameters)
    (total : (nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state).card +
      (nativeHits dummy right b.origin.primitive second.decoded second.source b.receipt.state).card ≤ 39)
    (safe : ¬ CheckpointAvailability.Disagreement NativeGoldColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeGoldBatchFamilyAvailability.reconstructed dummy (run program world).run.2)) :
    Failure dummy allocated primitive program world 19 := by
  by_cases confined : (nativeHits dummy left a.origin.primitive first.decoded first.source a.receipt.state).card ≤ 19
  · exact (failure_congr program world dummy left allocated fixed a.origin.primitive primitive 19).mp
      (accepted_matching_at first a 19 confined safe)
  · exact (failure_congr program world dummy right allocated (parameters.symm.trans fixed) b.origin.primitive primitive 19).mp
      (accepted_matching_at second b 19 (by omega) safe)

theorem conflicting_lifetime {A : Type} (program : Program A) (dummy : Digest) (ctx : Context)
    (primitive : GoldCommonSourceTable.Primitive ctx.parameters)
    (size : 2^NativeGoldBlockCode.logSize ctx.parameters.code = 32) (quota : ctx.parameters.queries.val = 128) :
    law {world | Failure dummy ctx primitive program world 19} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^96) ∂law := by
  apply (lifetime_at program dummy ctx primitive 19 size quota).trans
  apply lintegral_mono
  intro world
  apply mul_le_mul' le_rfl (rate_le 19 96 ?_)
  rw [← NNReal.coe_le_coe]
  norm_num

end
end FormalProof4FHE.HasteBoots.NativeFinalNoNearbyColumns

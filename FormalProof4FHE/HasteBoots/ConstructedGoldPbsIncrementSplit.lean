module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsAmbientSplit
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
@[expose] public section

/-! Deterministic split of the increment event of the calibrated native
Goldilocks PBS verifier along the key-product relation of the final key
switch. The relation has 27 single-PCS factor openings: slot `2*level` is the
evaluation source of digit `level`, slot `2*level+1` the public key source of
that level, slot 26 the evaluation source of the result. Each opening has a
source view in the ambient history (`Factor`), built exactly as the view of
the final coefficient source, and its table is read in the same flat
scalar/lane order as the extraction candidate.

Claimed: for an accepted standard-entry run observed in a truthful history,
`IncrementResidual` implies the shared hash `Bad` of that history, an unframed
factor opening, a non-primitive NTT table root, or, for views of all 27 factor
sources, one of `WrongKeyRows`, `WrongDigits`, `WrongProduct`,
`WrongTransform`. Also claimed: the digit count of the standard entry is 13,
all factor sources use the role-two parameter object, slot `2*level+1` opens
the key source with root number `level` of the switching key, and the flat
reading agrees with `NativeGoldExtractionCandidateCipher.increment`.

Not claimed: any probability bound; framing of the factor openings;
primitivity of the root returned by the table backend; that the evaluation
sources use the same flat layout as the coefficient sources (read from the
NTT relation, not proved here); a split of `WrongDigits` into the known-input,
radix, lookup and NTT links, whose coefficient sources are only opened by
batch PCS calls. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit
open ConstructedGoldPbsExperiment (Reference claimedAccumulator)
open ConstructedGoldPbsAmbientSplit (View candidate IncrementResidual)
open ConstructedGoldClassicalStandardEntry (original)
open ConstructedGoldClassicalKeySwitchEntry (Context Prefix program nativeContext)
open ConstructedGoldClassicalExtractionOrigin (entry)
open ConstructedGoldClassicalExtractionSourceOutput (radius)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress Receipt)
open NativeGoldKeySwitchMeaning (address address_bound)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored Tables)
open NativePrefixCodec (Vector)
open NativeUsizeMessage (Usize)
open NativeFields (Goldilocks goldilocksModulus)
open NativeBlindRotation (Poly Cipher digit)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- A proposed increment that is not the canonical one contradicts one link
of the evaluation-domain chain, for arbitrary proposed evaluation tables. -/
theorem increment_cases {q log levels : ℕ} [Fact q.Prime] (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(log+1)))
    (bits : ℕ) (key : NativeKeySwitch.Key q (2^log) levels) (mask : Poly q (2^log))
    (digits keys : Fin levels → Cipher q (2^log)) (result proposed : Cipher q (2^log))
    (wrong : proposed ≠ CanonicalKeySwitch.increment bits key mask) :
    (∃ level half, keys level half ≠ BlindRotationNTT.transform log psi (key level half)) ∨
      (∃ level half, digits level half ≠ BlindRotationNTT.transform log psi (digit bits level (-mask))) ∨
      (∃ half, result half ≠ ∑ level : Fin levels, digits level half * keys level half) ∨
      (∃ half, BlindRotationNTT.transform log psi (proposed half) ≠ result half) := by
  by_contra absent
  push Not at absent
  obtain ⟨keyRows,digitRows,product,final⟩ := absent
  apply wrong
  funext half
  apply BlindRotationNTT.transform_injective log psi primitive
  rw [final,product,CanonicalKeySwitch.increment_transform psi primitive]
  exact Finset.sum_congr rfl (fun level _ => by rw [digitRows,keyRows])

/-- Flat scalar reading of a cube/lane table at `lane + width*cell`; zero outside. -/
def flat {arity width : ℕ} (table : MatrixFold.Cube arity → Fin width → Goldilocks) (position : ℕ) : Goldilocks :=
  if inside : position < 2^arity*width then
    table ((FlatMatrixFold.index arity).symm ⟨position/width,Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)⟩)
      ⟨position%width,Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; simp at inside))⟩
  else 0

/-- The two polynomial rows of a flat table, in the mask/body layout of
`NativeGoldKeySwitchMeaning.address`. -/
def halves (n : ℕ) {arity width : ℕ} (table : MatrixFold.Cube arity → Fin width → Goldilocks) : Cipher goldilocksModulus n :=
  fun half index => flat table (address n half index)

/-- The extraction candidate increment is the same flat reading of its source. -/
theorem increment_eq_halves (ctx : NativeGoldKeySwitchExtraction.Context) (work : Work)
    (size : 2^work.claim.query.length*(ctx.input.parameters 0).width.val = 2*ctx.input.key.config.n.val)
    (source : MatrixFold.Cube work.claim.query.length → Fin (ctx.input.parameters 0).width.val → Goldilocks) :
    NativeGoldExtractionCandidateCipher.increment ctx work size source = halves ctx.input.key.config.n.val source := by
  funext half index
  have bound := address_bound ctx.input.key.config.n.val half index
  have inside : address ctx.input.key.config.n.val half index < 2^work.claim.query.length*(ctx.input.parameters 0).width.val := by
    rw [size]
    exact bound
  have cell : (NativeGoldExtractionCells.coordinates ctx work size).symm ⟨address ctx.input.key.config.n.val half index,bound⟩ =
      ((FlatMatrixFold.index work.claim.query.length).symm
        ⟨address ctx.input.key.config.n.val half index/(ctx.input.parameters 0).width.val,
          Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact inside)⟩,
        ⟨address ctx.input.key.config.n.val half index%(ctx.input.parameters 0).width.val,
          Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro zero; rw [zero] at inside; simp at inside))⟩) := by
    rw [Equiv.symm_apply_eq]
    apply Fin.ext
    rw [NativeGoldExtractionCells.coordinates_val]
    simp only [Equiv.apply_symm_apply]
    exact (Nat.mod_add_div _ _).symm
  simp only [NativeGoldExtractionCandidateCipher.increment,NativeGoldExtractionCandidateCipher.ofFlat,halves,flat,inside,↓reduceDIte,cell]

/-- The native division loop returns `fuel+1` when `base^fuel ≤ x < base^(fuel+1)`. -/
theorem loop_value (base : ℕ) (large : 2 ≤ base) (fuel x : ℕ) (lower : base^fuel ≤ x) (upper : x < base^(fuel+1)) :
    NativeGoldPbsDigits.loop base large x = fuel+1 := by
  have positive : 0 < base := by omega
  induction fuel generalizing x with
  | zero =>
      cases x with
      | zero => simp at lower
      | succ x =>
          rw [NativeGoldPbsDigits.loop,Nat.div_eq_of_lt (by simpa only [Nat.zero_add,pow_one] using upper),NativeGoldPbsDigits.loop]
  | succ fuel ih =>
      cases x with
      | zero =>
          have := Nat.pos_of_ne_zero (pow_ne_zero (fuel+1) (by omega : base ≠ 0))
          omega
      | succ x =>
          rw [NativeGoldPbsDigits.loop,ih ((x+1)/base) ((Nat.le_div_iff_mul_le positive).mpr (by simpa only [pow_succ] using lower))
            ((Nat.div_lt_iff_lt_mul positive).mpr (by simpa only [pow_succ] using upper))]

/-- Every source of the key-product relation is an evaluation source or a
public key source of the final key switch. -/
theorem source_parameters (input : NativeGoldKeySwitchWire.Input) (count : Usize) (sources : Vector (Oracle Stored))
    (computed : NativeGoldKeySwitchWire.productSources input count
      (NativeGoldPbsParameters.publicSources (input.parameters 2) input.key.roots) = some sources)
    (source : Oracle Stored) (member : source ∈ sources.val) :
    source.parameters = input.parameters 1 ∨ source.parameters = input.parameters 2 := by
  unfold NativeGoldKeySwitchWire.productSources at computed
  have ordered := NativeGoldNttRelationData.vector_spec _ _ computed
  rw [ordered] at member
  have evaluation : ∀ item ∈ (NativeGoldKeySwitchWire.evaluations input).val, item.parameters = input.parameters 1 := by
    intro item inside
    simp only [NativeGoldKeySwitchWire.evaluations,NativeGoldPbsParameters.publicSources,List.mem_map] at inside
    obtain ⟨root,_,rfl⟩ := inside
    rfl
  rcases List.mem_append.mp member with paired | last
  · obtain ⟨pair,zipped,inside⟩ := List.mem_flatMap.mp paired
    have parts := List.of_mem_zip zipped
    simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
    rcases inside with rfl | rfl
    · exact Or.inl (evaluation _ (List.mem_of_mem_take parts.1))
    · right
      have key := parts.2
      simp only [NativeGoldPbsParameters.publicSources,List.mem_map] at key
      obtain ⟨root,_,same⟩ := key
      rw [← same]
  · exact Or.inl (evaluation _ (List.mem_of_mem_drop (List.mem_of_mem_take last)))

/-- A source view, in `history`, of the single-PCS opening of factor `slot`
of the key-product relation of an accepted run. -/
structure Factor {Memory : Type} (dummy : Digest) (ctx : Context Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (history : List Observation) (slot : ℕ) where
  receipt : Receipt Memory
  member : receipt ∈ reached.product.progress.receipts
  index : receipt.call.index = slot
  source : reached.product.context.sources.val[slot]? = some receipt.call.source
  parameters : receipt.call.source.parameters = (entry ctx).initialized.parameters
  view : SingleOpeningRectangularAcceptance.View dummy
    (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before) world receipt.work history
    (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
      (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
      (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before) parameters)

/-- The two polynomial rows decoded from the source frozen in `history`. -/
def Factor.rows {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
    {reached : Reached Memory} {history : List Observation} {slot : ℕ}
    (factor : Factor dummy ctx world prior reached history slot) (n : ℕ) : Cipher goldilocksModulus n :=
  halves n (NativeGoldSingleSourceMeaning.View.cube factor.view radius)

/-- Some factor opening of the key-product relation is outside the native framing domain. -/
def Unframed {Memory : Type} (reached : Reached Memory) : Prop :=
  ∃ receipt ∈ reached.product.progress.receipts, ¬SingleOpeningAvailability.Framed
    (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before)

/-- Each factor slot of the accepted key-product relation carries a source
with the role-two parameter object. -/
theorem slot_source {Memory : Type} (ctx : Context Memory) (memory : Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (slot : ℕ) (inside : slot < 2*reached.product.front.bound.digits.val+1) :
    ∃ source, reached.product.context.sources.val[slot]? = some source ∧
      source.parameters = (entry ctx).initialized.parameters := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have keys := (NativeGoldKeySwitchPrefix.initialized (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front).2.2.1
  have preflight := (NativeGoldRelationAccepted.source_origin reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress front.verified).1
  have count := ((NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp preflight).2.2.1
  rw [NativeGoldKeySwitchWire.productShape_count _ _ _ assembled.1] at count
  have bound : slot < reached.product.context.sources.val.length := by rw [count]; exact inside
  refine ⟨reached.product.context.sources.val[slot],List.getElem?_eq_getElem bound,?_⟩
  have computedSources := assembled.2.1
  rw [keys] at computedSources
  rcases source_parameters _ _ _ computedSources _ (List.getElem_mem bound) with evaluation | key
  · exact evaluation
  · exact key

/-- An accepted factor opening has a source view in every truthful history
containing the verifier's observations, unless the shared hash state of that
history fails or the opening is unframed. -/
theorem factor_or_bad {Memory : Type} (dummy : Digest) (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (program ctx memory) world).run.2.Sublist history)
    (slot : ℕ) (inside : slot < 2*reached.product.front.bound.digits.val+1) :
    Nonempty (Factor dummy ctx world prior reached history slot) ∨ NativeRootFamilyLifetime.Bad dummy history ∨ Unframed reached := by
  classical
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  obtain ⟨source,found,parameters⟩ := slot_source ctx memory world prior reached work progress computed slot inside
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  obtain ⟨receipt,member,index,sourceAt,_,_,checked,log⟩ := NativeGoldRelationAccepted.opening_at_source reached.product.context single
    reached.product.ntt.memory world reached.product.prepared reached.product.machine reached.product.claim reached.product.query
    reached.product.parent reached.product.progress front.verified slot source found
  have inPrefix : (run (NativeGoldRelationVerification.program reached.product.context single reached.product.ntt.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front single batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchNttHistory.observations (nativeContext ctx prior).front single batch prior.progress.memory world
      reached.product.front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_right _ _).trans (List.sublist_append_right _ _)).trans
      (List.sublist_append_right _ _)).trans (List.sublist_append_right _ _)
  have inSwitch : (run (NativeGoldKeySwitchPrefix.program (nativeContext ctx prior).front single batch prior.progress.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program (nativeContext ctx prior) single batch prior.progress.memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2]
    exact List.sublist_append_left _ _
  have inHistory := ((log.trans inPrefix).trans inSwitch).trans
    ((ConstructedGoldClassicalExtractionHistory.keySwitch_observed ctx memory world prior reached work progress computed).trans observed)
  have same : receipt.call.source.parameters = (entry ctx).initialized.parameters := by rw [sourceAt]; exact parameters
  by_cases framed : SingleOpeningAvailability.Framed
      (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before)
  · rcases SingleOpeningRectangularAcceptance.accepted_view_or_bad dummy
        (receipt.call.context reached.product.context.tables reached.product.context.fieldFuel receipt.before) world receipt.work
        (AllocatedSingleOpeningOrigin.ofEntry (entry ctx)
          (ClassicalGoldRoleBundle.entry_good ctx.monomial.accumulator.radix.ntt.bundle (ClassicalGoldRoleBundle.roleIndex .finalCoefficients))
          _ same) history single reached.product.context.workerFuel receipt.memory
        ⟨framed,receipt.completion,receipt.after,checked.1,checked.2,inHistory⟩ truthful with view | bad
    · obtain ⟨view⟩ := view
      exact Or.inl ⟨⟨receipt,member,index,by rw [sourceAt]; exact found,same,view⟩⟩
    · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr ⟨receipt,member,framed⟩)

/-- Factor slot `2*level+1` opens the public key source with root number
`level` of the switching key, under the final key parameters. -/
theorem key_source {Memory : Type} {dummy : Digest} (ctx : Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx memory) world).run.1 = .verification prior (.verification reached (.verification work (.done progress))))
    {history : List Observation} (level : ℕ) (inside : level < reached.product.front.bound.digits.val)
    (factor : Factor dummy ctx world prior reached history (2*level+1)) :
    ∃ root, ctx.monomial.accumulator.radix.ntt.switching.roots.val[level]? = some root ∧
      factor.receipt.call.source = ⟨(nativeContext ctx prior).front.input.parameters 2,root⟩ := by
  let single := ctx.monomial.accumulator.radix.ntt.single
  let batch := ctx.monomial.accumulator.radix.ntt.batch
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin ctx memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext ctx prior) single batch prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front
  have assembled := NativeGoldKeySwitchPrefix.productContext_spec _ _ _ _ front.assembled
  have keys := (NativeGoldKeySwitchPrefix.initialized (nativeContext ctx prior).front single batch prior.progress.memory world
    reached.product.front reached.product.ntt reached.product.context _ native.front).2.2.1
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts _ _ world reached.product.front.bound front.bound
  have keyBound : level < (nativeContext ctx prior).front.input.key.roots.val.length := by rw [counts.2.2.1]; exact inside
  have digitBound : level < (nativeContext ctx prior).front.input.proof.evaluations.val.length := by rw [counts.2.2.2.2.1]; omega
  have keyAt : reached.product.front.keys.val[level]? =
      some ⟨(nativeContext ctx prior).front.input.parameters 2,(nativeContext ctx prior).front.input.key.roots.val[level]⟩ := by
    rw [keys]
    simp only [NativeGoldPbsParameters.publicSources,List.getElem?_map,List.getElem?_eq_getElem keyBound,Option.map_some]
  have digitAt : (NativeGoldKeySwitchWire.evaluations (nativeContext ctx prior).front.input).val[level]? =
      some ⟨(nativeContext ctx prior).front.input.parameters 1,(nativeContext ctx prior).front.input.proof.evaluations.val[level]⟩ := by
    simp only [NativeGoldKeySwitchWire.evaluations,NativeGoldPbsParameters.publicSources,List.getElem?_map,
      List.getElem?_eq_getElem digitBound,Option.map_some]
  have slots := NativeGoldKeySwitchNttHistory.product_digit_key_sources _ _ _ _ assembled.2.1 level inside _ _ digitAt keyAt
  exact ⟨_,List.getElem?_eq_getElem keyBound,Option.some.inj (factor.source.symm.trans slots.2)⟩

/-- The standard entry has thirteen key-switch digits. -/
theorem standard_digits {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress)))) :
    reached.product.front.bound.digits.val = 13 := by
  have outer := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ outer.2
  have front := NativeGoldKeySwitchPrefix.program_origin (nativeContext (original ctx) prior).front ctx.single ctx.batch
    prior.progress.memory world reached.product.front reached.product.ntt reached.product.context _ native.front
  have bound := NativeGoldKeySwitchBinding.binding_origin _ _ world reached.product.front.bound front.bound
  obtain ⟨config,_,counted,bits,_,_⟩ := NativeGoldKeySwitchWire.digits_spec _ _ bound.2.1
  obtain ⟨valid,value,_,_⟩ := NativeGoldPbsDigits.count_spec _ _ _ _ counted
  have five : NativeGoldPbsDigits.radix config.bits = 32 := by
    rw [bits]
    rfl
  rw [value]
  exact loop_value _ _ 12 _ (by rw [five]; decide) (by rw [five]; decide)

/-- Views of all 27 factor openings of the key-product relation. -/
abbrev Factors {Memory : Type} (dummy : Digest) (ctx : Context Memory) (world : World) (prior : Prefix Memory)
    (reached : Reached Memory) (history : List Observation) :=
  ∀ slot : Fin 27, Factor dummy ctx world prior reached history slot.val

variable {Memory : Type} {dummy : Digest} {ctx : Context Memory} {world : World} {prior : Prefix Memory}
  {reached : Reached Memory} {history : List Observation}

/-- Decoded evaluation source of digit `level` (slot `2*level`). -/
def digitRows (factors : Factors dummy ctx world prior reached history) (level : Fin 13) : Cipher goldilocksModulus (2^10) :=
  (factors ⟨2*level.val,by have := level.isLt; omega⟩).rows (2^10)

/-- Decoded public key source of `level` (slot `2*level+1`). -/
def keyRows (factors : Factors dummy ctx world prior reached history) (level : Fin 13) : Cipher goldilocksModulus (2^10) :=
  (factors ⟨2*level.val+1,by have := level.isLt; omega⟩).rows (2^10)

/-- Decoded evaluation source of the result (slot 26). -/
def resultRows (factors : Factors dummy ctx world prior reached history) : Cipher goldilocksModulus (2^10) :=
  (factors ⟨26,by decide⟩).rows (2^10)

/-- Field value of the NTT root the table backend loads for size 1024; zero if none. -/
def nttRoot (tables : Tables) : Goldilocks := (tables.load 10).elim 0 NativeGoldSolinas.value

/-- A decoded public key source is not the transform of the reference key row. -/
def WrongKeyRows (psi : Goldilocks) (key : NativeKeySwitch.Key goldilocksModulus (2^10) 13)
    (factors : Factors dummy ctx world prior reached history) : Prop :=
  ∃ level half, keyRows factors level half ≠ BlindRotationNTT.transform 10 psi (key level half)

/-- A decoded digit evaluation source is not the transform of the canonical
radix-`2^5` digit of the negated mask. -/
def WrongDigits (psi : Goldilocks) (mask : Poly goldilocksModulus (2^10))
    (factors : Factors dummy ctx world prior reached history) : Prop :=
  ∃ level half, digitRows factors level half ≠ BlindRotationNTT.transform 10 psi (digit 5 level (-mask))

/-- The decoded sources violate the key-product relation at some cell. -/
def WrongProduct (factors : Factors dummy ctx world prior reached history) : Prop :=
  ∃ half, resultRows factors half ≠ ∑ level : Fin 13, digitRows factors level half * keyRows factors level half

/-- The decoded result evaluation source is not the transform of the proposed increment. -/
def WrongTransform (psi : Goldilocks) (factors : Factors dummy ctx world prior reached history)
    (proposed : Cipher goldilocksModulus (2^10)) : Prop :=
  ∃ half, BlindRotationNTT.transform 10 psi (proposed half) ≠ resultRows factors half

/-- The four source-level links for one family of factor views. -/
def Links {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} {history : List Observation}
    (view : View dummy (original ctx) world prior reached work prepared history) (reference : Reference)
    (factors : Factors dummy (original ctx) world prior reached history) : Prop :=
  ∃ size : 2^work.claim.query.length*
      ((ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached).input.parameters 0).width.val = 2*1024,
    WrongKeyRows (nttRoot ctx.runtime.tables) reference.key.switching factors ∨
      WrongDigits (nttRoot ctx.runtime.tables) (claimedAccumulator ctx false) factors ∨
      WrongProduct factors ∨
      WrongTransform (nttRoot ctx.runtime.tables) factors
        (NativeGoldExtractionCandidateCipher.increment
          (ConstructedGoldClassicalExtractionObligations.nativeContext (original ctx) prior reached) work size
          (candidate dummy (original ctx) memory world prior reached work progress computed view radius))

/-- The increment event of an accepted standard-entry run observed in a
truthful history is the shared hash `Bad`, an unframed factor opening, a
non-primitive table root, or one of the four links for views of all factors. -/
theorem split {Memory : Type} (dummy : Digest) (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory)
    (world : World) (history : List Observation) (truthful : ObservationReplay.Agrees world history)
    (observed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist history)
    (prior : Prefix Memory) (reached : Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    {prepared : NativeGoldPcsWorkers.Prepared} (view : View dummy (original ctx) world prior reached work prepared history)
    (reference : Reference)
    (failed : IncrementResidual dummy ctx memory world prior reached work progress computed view reference) :
    NativeRootFamilyLifetime.Bad dummy history ∨ Unframed reached ∨
      ¬IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1)) ∨
      ∃ factors : Factors dummy (original ctx) world prior reached history,
        Links dummy ctx memory world prior reached work progress computed view reference factors := by
  classical
  obtain ⟨size,wrong⟩ := failed
  have digits := standard_digits ctx memory world prior reached work progress computed
  have each : ∀ slot : Fin 27, Nonempty (Factor dummy (original ctx) world prior reached history slot.val) ∨
      NativeRootFamilyLifetime.Bad dummy history ∨ Unframed reached := fun slot =>
    factor_or_bad dummy (original ctx) memory world prior reached work progress computed history truthful observed slot.val
      (by have := slot.isLt; omega)
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inl bad
  by_cases unframed : Unframed reached
  · exact Or.inr (Or.inl unframed)
  by_cases primitive : IsPrimitiveRoot (nttRoot ctx.runtime.tables) (2^(10+1))
  · have all : ∀ slot : Fin 27, Nonempty (Factor dummy (original ctx) world prior reached history slot.val) := fun slot =>
      (each slot).resolve_right (fun other => other.elim bad unframed)
    let factors : Factors dummy (original ctx) world prior reached history := fun slot => (all slot).some
    exact Or.inr (Or.inr (Or.inr ⟨factors,size,increment_cases (nttRoot ctx.runtime.tables) primitive 5 reference.key.switching
      (claimedAccumulator ctx false) (digitRows factors) (keyRows factors) (resultRows factors) _ wrong⟩))
  · exact Or.inr (Or.inr (Or.inl primitive))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsIncrementSplit

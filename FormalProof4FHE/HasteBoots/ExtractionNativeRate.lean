module
public import FormalProof4FHE.HasteBoots.RetainedPaddedExtractionNativeBound
public import FormalProof4FHE.HasteBoots.KeySwitchExtractionSoundness
public import FormalProof4FHE.HasteBoots.DecodedEvaluationKey
public import FormalProof4FHE.HasteBoots.KeySwitchSourceConstraints
public import FormalProof4FHE.HasteBoots.PackedCipherSource
public import FormalProof4FHE.HasteBoots.PCSParameters
public import FormalProof4FHE.HasteBoots.BalancedTwoOpeningColumns
public import FormalProof4FHE.HasteBoots.NativeFields
@[expose] public section

/-! The executed native extraction arithmetic formula, uniformly bounded over
adaptive private-memory branches without a conditional security certificate. -/
namespace FormalProof4FHE.HasteBoots.ExtractionNativeRate
noncomputable section
open NativeRootMessage (Digest)
variable {q c lanes : ℕ} [Fact q.Prime]
  {K Cfg Input Response Memory CommitMemory : Type}
  [Field K] [Algebra (ZMod q) K] [Fintype K] [DecidableEq K]
  [DecidableEq Input] [DecidableEq Digest] {H : Cfg → ℕ}
variable (base : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := c) (lanes := lanes)
  (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (heights := H))
  (radius : Memory → Unit → ℕ)

/-- The contribution of the extraction field tests before the coefficient opening. -/
def arithmetic (q c lanes : ℕ) [NeZero q] : ENNReal :=
  (((c : ENNReal)/Fintype.card (ZMod q))^(2^lanes) +
    ((((((2*(2^lanes)-1)*2+1 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes))) +
    (c : ENNReal)*((((((2*(2^lanes)-1)*3 : ℕ) : ENNReal)/Fintype.card (ZMod q))^(2^lanes))))

omit [DecidableEq Digest] in
/-- Four lanes in a 1024-coefficient polynomial leave eight coefficient variables.
For Goldilocks the three field tests together cost at most 2^-235. -/
theorem goldilocks_arithmetic : arithmetic NativeFields.goldilocksModulus 8 2 ≤ ((2 : ENNReal)^235)⁻¹ := by
  unfold arithmetic
  simp only [ZMod.card]
  unfold NativeFields.goldilocksModulus
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  norm_num

omit [DecidableEq Digest] in
/-- At the same width the BabyBear field-test expression already exceeds 2^-128. -/
theorem babyBear_arithmetic_above_target : ((2 : ENNReal)^128)⁻¹ < arithmetic NativeFields.babyBearModulus 8 2 := by
  unfold arithmetic
  simp only [ZMod.card]
  unfold NativeFields.babyBearModulus
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
    ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  norm_num

omit [DecidableEq Digest] in
/-- With 128 shared draws, a false coded response near a correct codeword
can pass with probability at most 2^-139 outside the earlier exceptional event.
The challenged test and the two codewords can depend on all preceding coins. -/
theorem final_source_near_shared {F Challenge Test : Type} [Field F] [DecidableEq F]
    [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (coins : ProbComp Challenge) (bad : Challenge → Prop)
    (raw claimed : Challenge → Test → Fin (2^5) → Fin 4 → F)
    (near : ∀ challenge, ¬bad challenge → ∃ test correct,
      correct ∈ BlockCode.code domain 8 4 ∧ claimed challenge test ∈ BlockCode.code domain 8 4 ∧
      correct ≠ claimed challenge test ∧ hammingDist (raw challenge test) correct ≤ 8) :
    Pr{let challenge ← coins; let draw ← $ᵗ (Fin 128 → Fin (2^5))}[
      ∀ test, ColumnOpening.Agrees (raw challenge test) (claimed challenge test) draw] ≤
      Pr{let challenge ← coins}[bad challenge] + ((2 : ENNReal)^139)⁻¹ := by
  refine (ColumnOpening.adaptive_shared_bound coins raw claimed bad 128 17 ?_).trans (add_le_add le_rfl ?_)
  · intro challenge outside
    obtain ⟨test, correct, coded, alleged, different, close⟩ := near challenge outside
    have discrepancy := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 8
      (raw challenge test) correct (claimed challenge test) coded alleged different close
    rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at discrepancy
    exact ⟨test, discrepancy⟩
  · rw [Fintype.card_fin]
    change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

open scoped Classical in
omit [DecidableEq Digest] in
/-- For responses fixed before the shared draw, all checks pass exactly when
the draw stays in the intersection of their agreement sets. -/
theorem final_source_shared_probability {Symbol Test : Type}
    [SampleableType (Fin 128 → Fin (2^5))]
    (raw claimed : Test → Fin (2^5) → Symbol) :
    let allowed := Finset.univ.filter (fun j => ∀ t, raw t j = claimed t j)
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∀ t, ColumnOpening.Agrees (raw t) (claimed t) draw] =
      ((allowed.card : ENNReal)/32)^128 := by
  classical
  intro allowed
  have same : (fun draw : Fin 128 → Fin (2^5) => ∀ t, ColumnOpening.Agrees (raw t) (claimed t) draw) =
      (fun draw => ∀ i, draw i ∈ allowed) := by
    funext draw
    simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and, ColumnOpening.Agrees]
    exact propext ⟨fun h i t => h t i, fun h t i => h i t⟩
  rw [same, ColumnOpening.probability_all_draws_in, Fintype.card_fin]
  rfl

omit [DecidableEq Digest] in
/-- Outside every decoding ball, an arithmetic failure requires a nonzero
finished response in addition to passing both column checks. -/
theorem final_source_far_checks {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} 
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response) (draw : Fin 128 → Fin (2^5))
    (far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ radius) :
    SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse
      ((matrix,response),draw) ↔ MatrixResponse.finishMessage right (structuredResponse matrix response) ≠ 0 ∧
      MatrixOpeningSecurity.Checks (m := 8) domain word matrix (testResponse matrix response) draw ∧
      MatrixOpeningSecurity.Checks (m := 8) domain word (MatrixResponse.weights left)
        (structuredResponse matrix response) draw := by
  classical
  have extracted := MatrixResponse.extractTable_encoded domain (by decide : 8 ≤ Fintype.card (Fin (2^5)))
    capacity (0 : Left → Fin size → Fin 4 → F)
  have zeroWord : (fun (pos : Fin (2^5)) (_row : Left × Fin 4) =>
      BlockEncoder.encode domain (RowLayout.padded (m := 8) (b := 4) (fun _ : Fin size => (0 : F))) pos) = 0 := by
    funext pos row lane
    simp [BlockEncoder.encode, RowLayout.padded]
  rw [show (fun pos row => BlockEncoder.encode domain (RowLayout.padded (m := 8)
    (fun right => (0 : Left → Fin size → Fin 4 → F) row.1 right row.2)) pos) = _ from zeroWord] at extracted
  unfold SharedMatrixSampling.ArithmeticBad MatrixOpeningSecurity.extract
  rw [CommonSource.decode_fallback _ _ _ far]
  change MatrixResponse.extractTable domain capacity 0 = 0 at extracted
  rw [extracted]
  simp [matrixEvaluation]

omit [DecidableEq Digest] in
/-- A single random-test lane with a different nearby codeword bounds the joint failure even when all structured checks agree. -/
theorem final_source_test_lane_alternative {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response)
    (lane : Fin 4) (reference : Fin (2^5) → Fin 4 → F)
    (coded : reference ∈ BlockCode.code domain 8 4)
    (close : hammingDist (StructuredOpening.combine (matrix lane) word) reference ≤ 8)
    (different : reference ≠ MatrixOpeningSecurity.encodeMessages (m := 8) domain
      (testResponse matrix response) lane) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity radius word
      left right testResponse structuredResponse ((matrix,response),draw)] ≤ ((2 : ENNReal)^139)⁻¹ := by
  classical
  let messages := testResponse matrix response
  let claimed := MatrixOpeningSecurity.encodeMessages (m := 8) domain messages
  have distance := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 8 _ reference (claimed lane)
    coded (BlockEncoder.encode_mem_code domain (RowLayout.padded (m := 8) (messages lane))) different close
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at distance
  refine (prEvent_mono _ _ _ (fun _ h => h.2.1)).trans ((ColumnOpening.shared_bound
    (fun l => StructuredOpening.combine (matrix l) word) claimed 128 17 ⟨lane,distance⟩).trans ?_)
  change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- A nearby reference with a wrong folded value only requires separate accounting
when the prover returns precisely that reference on every structured lane. -/
theorem final_source_projected_alternative {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response)
    (reference : Fin 4 → Fin (2^5) → Fin 4 → F)
    (coded : ∀ lane, reference lane ∈ BlockCode.code domain 8 4)
    (safe : MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response) ≠ reference ∨
      MatrixResponse.finishEncoded domain capacity right reference =
      matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word))
    (close : ∀ lane, hammingDist (StructuredOpening.combine (MatrixResponse.weights left lane) word)
      (reference lane) ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity radius word
      left right testResponse structuredResponse ((matrix,response),draw)] ≤ ((2 : ENNReal)^139)⁻¹ := by
  classical
  let messages := structuredResponse matrix response
  let claimed := MatrixOpeningSecurity.encodeMessages (m := 8) domain messages
  by_cases equal : claimed = reference
  · have value := safe.resolve_left (fun different => different equal)
    have actual := congrArg (MatrixResponse.finishEncoded domain capacity right) equal
    change MatrixResponse.finishEncoded domain capacity right
      (fun lane => BlockEncoder.encode domain (RowLayout.padded (m := 8) (messages lane))) = _ at actual
    rw [MatrixResponse.finishEncoded_padded domain (by decide) capacity] at actual
    exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => h.1 (actual.trans value))).le.trans bot_le
  have someLane : ∃ lane, claimed lane ≠ reference lane := by
    by_contra! same
    exact equal (funext same)
  obtain ⟨lane, nonzero⟩ := someLane
  have distance := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 8 _ (reference lane) (claimed lane)
    (coded lane)
    (BlockEncoder.encode_mem_code domain (RowLayout.padded (m := 8) (messages lane))) (Ne.symm nonzero) (close lane)
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at distance
  refine (prEvent_mono _ _ _ (fun _ h => h.2.2)).trans ((ColumnOpening.shared_bound (fun l => StructuredOpening.combine (MatrixResponse.weights left l) word) claimed 128 17 ⟨lane,distance⟩).trans ?_)
  change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- Per-lane coded references can be dense and can have different error positions.
Only their finished value must equal the extracted evaluation. -/
theorem final_source_projected_reference {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response)
    (reference : Fin 4 → Fin (2^5) → Fin 4 → F)
    (coded : ∀ lane, reference lane ∈ BlockCode.code domain 8 4)
    (value : MatrixResponse.finishEncoded domain capacity right reference =
      matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word))
    (close : ∀ lane, hammingDist (StructuredOpening.combine (MatrixResponse.weights left lane) word)
      (reference lane) ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity radius word
      left right testResponse structuredResponse ((matrix,response),draw)] ≤ ((2 : ENNReal)^139)⁻¹ :=
  final_source_projected_alternative domain capacity radius word left right testResponse structuredResponse
    matrix response reference coded (Or.inr value) close

omit [DecidableEq Digest] in
/-- Far sources whose structured projections each lie within eight columns of zero. -/
theorem final_source_far_projected_near_zero {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response)
    (far : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ radius)
    (close : ∀ lane, hammingDist (StructuredOpening.combine (MatrixResponse.weights left lane) word) 0 ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity radius word
      left right testResponse structuredResponse ((matrix,response),draw)] ≤ ((2 : ENNReal)^139)⁻¹ := by
  classical
  let messages := structuredResponse matrix response
  let claimed := MatrixOpeningSecurity.encodeMessages (m := 8) domain messages
  by_cases zero : MatrixResponse.finishMessage right messages = 0
  · exact (prEvent_eq_zero_of_forall_not _ _ (fun draw h =>
      ((final_source_far_checks domain capacity radius word left right testResponse structuredResponse
        matrix response draw far).mp h).1 zero)).le.trans bot_le
  have someLane : ∃ lane, claimed lane ≠ 0 := by
    by_contra! allZero
    have equal : claimed = MatrixOpeningSecurity.encodeMessages (m := 8) domain (0 : Fin 4 → Fin size → F) := by
      funext lane pos channel
      rw [allZero lane]
      simp [MatrixOpeningSecurity.encodeMessages, BlockEncoder.encode, RowLayout.padded]
    have finish := congrArg (MatrixResponse.finishEncoded domain capacity right) equal
    change MatrixResponse.finishEncoded domain capacity right (fun lane => BlockEncoder.encode domain (RowLayout.padded (m := 8) (messages lane))) = MatrixResponse.finishEncoded domain capacity right (fun _ : Fin 4 => BlockEncoder.encode domain (RowLayout.padded (m := 8) (0 : Fin size → F))) at finish
    simp only [MatrixResponse.finishEncoded_padded domain (by decide) capacity] at finish
    apply zero
    refine finish.trans ?_
    change (∑ r, (right r).mulVec (0 : Fin 4 → F)) = 0
    simp
  obtain ⟨lane, nonzero⟩ := someLane
  have distance := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 8 _ 0 (claimed lane)
    (BlockCode.code domain 8 4).zero_mem
    (BlockEncoder.encode_mem_code domain (RowLayout.padded (m := 8) (messages lane))) (Ne.symm nonzero) (close lane)
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at distance
  refine (prEvent_mono _ _ _ (fun _ h => h.2.2)).trans ((ColumnOpening.shared_bound (fun l => StructuredOpening.combine (MatrixResponse.weights left l) word) claimed 128 17 ⟨lane,distance⟩).trans ?_)
  change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

open scoped Classical in
omit [DecidableEq Digest] in
/-- Conditional arithmetic failure of the actual matrix checks once the test
and response have been fixed. Both checks use the same ordered columns. -/
theorem final_source_response_probability {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response) :
    let wrong := MatrixResponse.finishMessage right (structuredResponse matrix response) ≠
      matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)
    let raw := fun lane j => (StructuredOpening.combine (matrix lane) word j,
      StructuredOpening.combine (MatrixResponse.weights left lane) word j)
    let claimed := fun lane j =>
      (MatrixOpeningSecurity.encodeMessages (m := 8) domain (testResponse matrix response) lane j,
       MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response) lane j)
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity radius word
      left right testResponse structuredResponse ((matrix,response),draw)] =
      if wrong then (((Finset.univ.filter (fun j => ∀ lane, raw lane j = claimed lane j)).card : ENNReal)/32)^128
      else 0 := by
  classical
  intro wrong raw claimed
  by_cases bad : wrong
  · simp only [bad, ite_true]
    refine Eq.trans ?_ ((final_source_shared_probability raw claimed).trans ?_)
    swap
    · congr 4
      ext j
      simp
    apply prEvent_congr
    intro draw
    change (wrong ∧ _ ∧ _) ↔ _
    exact ⟨fun ⟨_, first, second⟩ lane i => Prod.ext (first lane i) (second lane i),
      fun h => ⟨bad, fun lane i => congrArg Prod.fst (h lane i), fun lane i => congrArg Prod.snd (h lane i)⟩⟩
  · simp only [bad, ite_false]
    exact prEvent_eq_zero_of_forall_not _ _ (fun _ h => bad h.1)

omit [DecidableEq Digest] in
/-- For a source within eight columns of a coded matrix, every fixed pair of
native responses has arithmetic failure probability at most 2^-139. -/
theorem final_source_response_near {F Left Response : Type} [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) 
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (matrix : Fin 4 → (Left × Fin 4) → F) (response : Response)
    (near : ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[SharedMatrixSampling.ArithmeticBad domain capacity 8 word
      left right testResponse structuredResponse ((matrix,response),draw)] ≤ ((2 : ENNReal)^139)⁻¹ := by
  classical
  let code := BlockCode.code domain 8 4
  let source := CommonSource.decode code 8 word
  have good := CommonSource.decode_nearby code 8 word near
  have enough : 8 ≤ Fintype.card (Fin (2^5)) := by decide
  have bound := StructuredOpening.near_falseValue_bound code 8 128 word source
    (MatrixResponse.weights left)
    (MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response))
    (MatrixResponse.finishEncoded domain capacity right) good.1 good.2
    (fun lane => BlockEncoder.encode_mem_code domain (RowLayout.padded (m := 8) (structuredResponse matrix response lane)))
  refine (prEvent_mono _ _ _ ?_).trans (bound.trans ?_)
  · intro draw accepted
    refine ⟨?_, accepted.2.2⟩
    unfold MatrixOpeningSecurity.encodeMessages
    rw [MatrixResponse.finishEncoded_padded domain enough capacity,
      MatrixResponse.finish_structured_eq_evaluation domain enough capacity left right source good.1]
    exact accepted.1
  · dsimp only [code]
    rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin]
    change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

open OracleSpec OracleComp BinaryTree in
/-- The same execution budget covers a nearby coded source or sparse structured projections. -/
theorem final_source_executed_near_or_sparse {F Left Response Result Payload : Type} [SampleableType Digest] [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (coins : ProbComp (Fin 4 → (Left × Fin 4) → F))
    (respond : (Fin 4 → (Left × Fin 4) → F) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → F) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (covered : (∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ 8) ∨
      (∀ lane, hammingDist (StructuredOpening.combine (MatrixResponse.weights left lane) word) 0 ≤ 8)) :
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp)
      enc dummy shape) (InteractiveSampling.complete coins respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity 8 word left right testResponse structuredResponse outcome.1.1]
      ≤ ((2 : ENNReal)^139)⁻¹ := by
  refine (InteractiveSampling.earlier_event_le enc dummy shape coins respond _ next state _).trans ?_
  rw [InteractiveSampling.run_program, prEvent_map, InteractiveSampling.experiment]
  apply prEvent_bind_le_of_forall_le
  intro history
  by_cases near : ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧ hammingDist word source ≤ 8
  · simpa only [prEvent_norm, InteractiveSampling.restore] using
      final_source_response_near domain capacity word left right testResponse structuredResponse
        history.1 history.2.1 near
  · simpa only [prEvent_norm, InteractiveSampling.restore] using
      final_source_far_projected_near_zero domain capacity 8 word left right testResponse structuredResponse
        history.1 history.2.1 near (covered.resolve_left near)

open OracleSpec OracleComp BinaryTree in
/-- Near-source arithmetic failure on the complete shared-handler execution,
including prover queries before the column draw and its later continuation. -/
theorem final_source_executed_near {F Left Response Result Payload : Type} [SampleableType Digest] [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (coins : ProbComp (Fin 4 → (Left × Fin 4) → F))
    (respond : (Fin 4 → (Left × Fin 4) → F) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → F) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (near : ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ 8) :
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp)
      enc dummy shape) (InteractiveSampling.complete coins respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity 8 word left right testResponse structuredResponse outcome.1.1]
      ≤ ((2 : ENNReal)^139)⁻¹ :=
  final_source_executed_near_or_sparse domain capacity word left right testResponse structuredResponse
    enc dummy shape coins respond next state (Or.inl near)

open OracleSpec OracleComp BinaryTree in
open scoped Classical in
/-- Weight both column checks by the actual response and cache law, including far sources. -/
theorem final_source_executed_weighted {F Left Response Result Payload : Type} [SampleableType Digest] [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (coins : ProbComp (Fin 4 → (Left × Fin 4) → F))
    (respond : (Fin 4 → (Left × Fin 4) → F) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → F) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    :
    let handler := CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape
    let prior := AdaptiveResponse.choose coins (fun matrix => (simulateQ handler (respond matrix)).run state)
    Pr{let outcome ← (simulateQ handler
      (InteractiveSampling.complete coins respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse outcome.1.1] ≤
      ∑' h, Pr{let x ← prior}[x = h] * (
        let matrix := h.1
        let response := h.2.1
        let wrong := MatrixResponse.finishMessage right (structuredResponse matrix response) ≠
          matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)
        let raw := fun lane j => (StructuredOpening.combine (matrix lane) word j,
          StructuredOpening.combine (MatrixResponse.weights left lane) word j)
        let claimed := fun lane j =>
          (MatrixOpeningSecurity.encodeMessages (m := 8) domain (testResponse matrix response) lane j,
           MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response) lane j)
        if wrong then (((Finset.univ.filter (fun j => ∀ lane, raw lane j = claimed lane j)).card : ENNReal)/32)^128
        else 0) := by
  classical
  dsimp only
  refine (InteractiveSampling.earlier_event_le enc dummy shape coins respond _ next state _).trans ?_
  rw [InteractiveSampling.run_program, prEvent_map, InteractiveSampling.experiment, prEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro h
  apply mul_le_mul' le_rfl
  simpa only [prEvent_norm, InteractiveSampling.restore] using
    (final_source_response_probability domain capacity radius word left right testResponse structuredResponse
      h.1 h.2.1).le

open OracleSpec OracleComp BinaryTree in
open scoped Classical in
/-- Charge histories with a wrong value and more than the chosen number of common agreeing columns before sampling the opening. -/
theorem final_source_executed_threshold_charge {F Left Response Result Payload : Type} [SampleableType Digest] [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius cap : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (coins : ProbComp (Fin 4 → (Left × Fin 4) → F))
    (respond : (Fin 4 → (Left × Fin 4) → F) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → F) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    :
    let handler := CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape
    let prior := AdaptiveResponse.choose coins (fun matrix => (simulateQ handler (respond matrix)).run state)
    Pr{let outcome ← (simulateQ handler
      (InteractiveSampling.complete coins respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse outcome.1.1] ≤
      Pr{let h ← prior}[
        let matrix := h.1
        let response := h.2.1
        let wrong := MatrixResponse.finishMessage right (structuredResponse matrix response) ≠
          matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)
        let raw := fun lane j => (StructuredOpening.combine (matrix lane) word j,
          StructuredOpening.combine (MatrixResponse.weights left lane) word j)
        let claimed := fun lane j =>
          (MatrixOpeningSecurity.encodeMessages (m := 8) domain (testResponse matrix response) lane j,
           MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response) lane j)
        wrong ∧ cap < (Finset.univ.filter (fun j => ∀ lane, raw lane j = claimed lane j)).card] +
        ((cap : ENNReal)/32)^128 := by
  classical
  intro handler prior
  refine (InteractiveSampling.earlier_event_le enc dummy shape coins respond _ next state _).trans ?_
  rw [InteractiveSampling.run_program, prEvent_map, InteractiveSampling.experiment]
  apply prEvent_bind_le_prEvent_add prior
  intro h outside
  simp only [prEvent_norm, InteractiveSampling.restore]
  rw [final_source_response_probability]
  split_ifs with incorrect
  · have few := Nat.le_of_not_gt (fun dense => outside ⟨incorrect,dense⟩)
    exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr few) 32) 128
  · exact bot_le

open OracleSpec OracleComp BinaryTree in
open scoped Classical in
/-- Charge histories with a wrong value and at least sixteen common agreeing columns before sampling the opening. -/
theorem final_source_executed_dense_charge {F Left Response Result Payload : Type} [SampleableType Digest] [Field F] [DecidableEq F]
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → F) → Response → Fin 4 → Fin size → F)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (coins : ProbComp (Fin 4 → (Left × Fin 4) → F))
    (respond : (Fin 4 → (Left × Fin 4) → F) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → F) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    :
    let handler := CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape
    let prior := AdaptiveResponse.choose coins (fun matrix => (simulateQ handler (respond matrix)).run state)
    Pr{let outcome ← (simulateQ handler
      (InteractiveSampling.complete coins respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse outcome.1.1] ≤
      Pr{let h ← prior}[
        let matrix := h.1
        let response := h.2.1
        let wrong := MatrixResponse.finishMessage right (structuredResponse matrix response) ≠
          matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)
        let raw := fun lane j => (StructuredOpening.combine (matrix lane) word j,
          StructuredOpening.combine (MatrixResponse.weights left lane) word j)
        let claimed := fun lane j =>
          (MatrixOpeningSecurity.encodeMessages (m := 8) domain (testResponse matrix response) lane j,
           MatrixOpeningSecurity.encodeMessages (m := 8) domain (structuredResponse matrix response) lane j)
        wrong ∧ 16 ≤ (Finset.univ.filter (fun j => ∀ lane, raw lane j = claimed lane j)).card] +
        ((2 : ENNReal)^139)⁻¹ := by
  classical
  intro handler prior
  refine (final_source_executed_threshold_charge domain capacity radius 15 word left right testResponse
    structuredResponse enc dummy shape coins respond next state).trans (add_le_add le_rfl ?_)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

open OracleComp in
open scoped Classical in
omit [DecidableEq Digest] in
/-- Exact false-claim contribution for a history-dependent response family
fixed before the native shared draw. Histories where the claim is correct
contribute zero, even when all their columns agree. -/
theorem final_source_weighted_false {Symbol Test History : Type}
    [SampleableType (Fin 128 → Fin (2^5))]
    (prior : ProbComp History) (wrong : History → Prop)
    (raw claimed : History → Test → Fin (2^5) → Symbol) :
    Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> ($ᵗ (Fin 128 → Fin (2^5)) : ProbComp _))}[
      wrong pair.1 ∧ ∀ t, ColumnOpening.Agrees (raw pair.1 t) (claimed pair.1 t) pair.2] =
    ∑' h, Pr{let x ← prior}[x = h] * (if wrong h then
      (((Finset.univ.filter (fun j => ∀ t, raw h t j = claimed h t j)).card : ENNReal)/32)^128
      else 0) := by
  classical
  rw [prEvent_bind_eq_tsum]
  congr 1
  funext h
  by_cases bad : wrong h
  · simp only [prEvent_map, bad, true_and, ite_true, final_source_shared_probability]
  · simp only [prEvent_map, bad, false_and, ite_false, prEvent_false, mul_zero]

open scoped Classical in
omit [DecidableEq Digest] in
/-- With an adaptive earlier challenge, even a far response contributes at most
2^-139 on branches having at most 15 common agreeing columns. -/
theorem final_source_sparse_shared {Symbol Test Challenge : Type}
    [SampleableType (Fin 128 → Fin (2^5))]
    (coins : ProbComp Challenge) (raw claimed : Challenge → Test → Fin (2^5) → Symbol) :
    Pr{let c ← coins; let draw ← $ᵗ (Fin 128 → Fin (2^5))}[
      (Finset.univ.filter (fun j => ∀ t, raw c t j = claimed c t j)).card ≤ 15 ∧
      ∀ t, ColumnOpening.Agrees (raw c t) (claimed c t) draw] ≤ ((2 : ENNReal)^139)⁻¹ := by
  classical
  let accepts := fun (c : Challenge) (draw : Fin 128 → Fin (2^5)) =>
    (Finset.univ.filter (fun j => ∀ t, raw c t j = claimed c t j)).card ≤ 15 ∧
    ∀ t, ColumnOpening.Agrees (raw c t) (claimed c t) draw
  have point (c : Challenge) : Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[accepts c draw] ≤ ((2 : ENNReal)^139)⁻¹ := by
    by_cases few : (Finset.univ.filter (fun j => ∀ t, raw c t j = claimed c t j)).card ≤ 15
    · simp only [accepts, few, true_and, final_source_shared_probability]
      refine (pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr few) 32) 128).trans ?_
      apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => few h.1)).le.trans bot_le
  have impossible : Pr{let _ ← coins}[False] = 0 :=
    prEvent_eq_zero_of_forall_not _ _ (fun _ h => h)
  simpa only [prEvent_norm, accepts, impossible, zero_add] using prEvent_bind_le_prEvent_add coins
    (fun c => do let draw ← $ᵗ (Fin 128 → Fin (2^5)); pure (c, draw))
    (fun _ => False) (fun p => accepts p.1 p.2)
    (fun c _ => by simpa only [prEvent_norm] using point c)

omit [DecidableEq Digest] in
/-- Ten sets of sixteen columns in a 32-column block cannot all have pairwise
intersection at most seven. Count ordered pairs of incidences at each column. -/
private theorem ten_column_sets (sets : Fin 10 → Finset (Fin 32))
    (size : ∀ i, (sets i).card = 16)
    (overlap : ∀ i j, i ≠ j → (sets i ∩ sets j).card ≤ 7) : False := by
  classical
  let bit : Fin 10 → Fin 32 → ℕ := fun i x => if x ∈ sets i then 1 else 0
  let load := fun x => ∑ i, bit i x
  have total : ∑ x, load x = 160 := by
    unfold load
    rw [Finset.sum_comm]
    simp [bit, size]
  have cross (i j : Fin 10) :
      ∑ x, bit i x * bit j x = (sets i ∩ sets j).card := by
    simp only [bit, ite_mul, one_mul, zero_mul, ← ite_and]
    simp
    apply congrArg Finset.card
    ext x
    simp
  have square : ∑ x, load x ^ 2 = ∑ i, ∑ j, (sets i ∩ sets j).card := by
    simp only [load, pow_two, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    simp_rw [cross]
    exact Finset.sum_congr rfl fun j _ => congrArg Finset.card (Finset.inter_comm (sets j) (sets i))
  have row (i : Fin 10) : (∑ j, (sets i ∩ sets j).card) ≤ 79 := by
    calc
      _ ≤ ∑ j : Fin 10, (if i = j then 16 else 7 : ℕ) := by
        apply Finset.sum_le_sum
        intro j _
        split_ifs with h
        · simp [← h, size]
        · exact overlap i j h
      _ = 79 := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        have rest : (∑ x ∈ Finset.univ.erase i, (if i = x then 16 else 7 : ℕ)) =
            ∑ _x ∈ Finset.univ.erase i, 7 := Finset.sum_congr rfl fun x hx =>
              by simp [(Finset.ne_of_mem_erase hx).symm]
        simp [rest, Finset.card_erase_of_mem]
  have upper : ∑ x, load x ^ 2 ≤ 790 := by
    rw [square]
    exact (Finset.sum_le_sum (fun i _ => row i)).trans_eq (by decide)
  have lower := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 32)))
    (f := fun x => 10 * load x) (g := fun x => load x ^ 2 + 25)
    (fun x _ => by have h := sq_nonneg ((load x : ℤ) - 5); zify; nlinarith)
  simp only [← Finset.mul_sum, total, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at lower
  omega

omit [DecidableEq Digest] in
/-- At most nine distinct final-source codewords fit a fixed received word on
sixteen or more columns, uniformly in the field and the received word. -/
theorem final_source_list_size {F : Type} [Field F] [DecidableEq F]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Fin 4 → F)
    (candidates : Finset (Fin (2^5) → Fin 4 → F))
    (coded : ∀ w ∈ candidates, w ∈ BlockCode.code domain 8 4)
    (fits : ∀ w ∈ candidates, 16 ≤ (Finset.univ.filter fun x => raw x = w x).card) :
    candidates.card ≤ 9 := by
  classical
  by_contra! many
  let select : Fin 10 ↪ candidates :=
    (Fin.castLEEmb (show 10 ≤ candidates.card by omega)).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe candidates)).symm.toEmbedding
  have pick (i : Fin 10) := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ.filter fun x => raw x = (select i).val x))
    (show (∅ : Finset (Fin 32)).card ≤ 16 by decide) (fits _ (select i).property)
  choose sets _ inside size using pick
  apply ten_column_sets sets size
  intro i j distinct
  have different : (select i).val ≠ (select j).val :=
    fun h => distinct (select.injective (Subtype.ext h))
  have dist := Code.minDist_le_dist (coded _ (select i).property) (coded _ (select j).property) different
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at dist
  have agree := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun x => (select i).val x = (select j).val x)
  change _ + hammingDist (select i).val (select j).val = 32 at agree
  have subset : sets i ∩ sets j ⊆ Finset.univ.filter (fun x => (select i).val x = (select j).val x) := by
    intro x hx
    obtain ⟨left, right⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp (inside i left)).2.symm.trans (Finset.mem_filter.mp (inside j right)).2⟩
  have small {a b : ℕ} (sum : a + b = 32) (far : 25 ≤ b) : a ≤ 7 := by omega
  exact (Finset.card_le_card subset).trans (small agree dist)

open scoped Classical in
omit [DecidableEq Digest] in
/-- A complete response fitting k columns limits any distinct coded response
to at most 39-k fitting columns across the same test and structured lanes. -/
theorem final_source_joint_pair_agreement {F Test : Type} [Field F] [DecidableEq F]
    (domain : Fin (2^5) ↪ F) (raw first second : Fin (2^5) → Test → Fin 4 → F)
    (firstC : ∀ t, (fun x => first x t) ∈ BlockCode.code domain 8 4)
    (secondC : ∀ t, (fun x => second x t) ∈ BlockCode.code domain 8 4)
    (different : first ≠ second) :
    (Finset.univ.filter (fun x => raw x = first x)).card +
      (Finset.univ.filter (fun x => raw x = second x)).card ≤ 39 := by
  classical
  have witness : ∃ t, (fun x => first x t) ≠ (fun x => second x t) := by
    by_contra! same
    exact different (by funext x t; exact congrFun (same t) x)
  obtain ⟨t, unequal⟩ := witness
  have lower := Code.minDist_le_dist (firstC t) (secondC t) unequal
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at lower
  have total := (CommonSource.row_distance_le first second t).trans (hammingDist_triangle first raw second)
  rw [hammingDist_comm first raw] at total
  have count (w : Fin (2^5) → Test → Fin 4 → F) :
      (Finset.univ.filter (fun x => raw x = w x)).card + hammingDist raw w = 32 :=
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x => raw x = w x)
  have left := count first
  have right := count second
  change 25 ≤ _ at lower
  omega

open scoped Classical in
omit [DecidableEq Digest] in
/-- Interpolating the original rows on eight fixed columns supplies a single
source for every later weight family whose coded responses fit those columns. -/
theorem final_source_common_interpolant {F Row Test : Type} [Field F] [DecidableEq F] [Fintype Row]
    (domain : Fin (2^5) ↪ F) (word : Fin (2^5) → Row → Fin 4 → F)
    (known : Finset (Fin (2^5))) (count : known.card = 8) :
    ∃ source : Fin (2^5) → Row → Fin 4 → F,
      CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      (∀ j ∈ known, source j = word j) ∧
      ∀ (weights : Test → Row → F) (claimed : Fin (2^5) → Test → Fin 4 → F),
        (∀ t, (fun j => claimed j t) ∈ BlockCode.code domain 8 4) →
        (∀ j ∈ known, ∀ t, StructuredOpening.combine (weights t) word j = claimed j t) →
        (fun j t => StructuredOpening.combine (weights t) source j) = claimed := by
  classical
  obtain ⟨messages, fit, _⟩ := ResponseCoefficients.existsUnique_source_on_columns domain known word count
  let source := fun j row => BlockEncoder.encode domain (messages row) j
  have coded : CommonSource.RowsIn (BlockCode.code domain 8 4) source :=
    fun row => BlockEncoder.encode_mem_code domain (messages row)
  have same (j) (hj : j ∈ known) : source j = word j := funext (fit j hj)
  refine ⟨source, coded, same, ?_⟩
  intro weights claimed claimedC agrees
  let first := fun j t => StructuredOpening.combine (weights t) source j
  by_contra diff
  have limit := final_source_joint_pair_agreement domain first first claimed
    (fun t => StructuredOpening.combine_mem _ (weights t) source coded) claimedC diff
  have subset : known ⊆ Finset.univ.filter (fun x => first x = claimed x) := by
    intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext (fun t => ?_)⟩
    simpa only [first, StructuredOpening.combine, same j hj] using agrees j hj t
  have enough := Finset.card_le_card subset
  have self : (Finset.univ.filter (fun x => first x = first x)).card = 32 := by simp
  have bound : (Finset.univ.filter (fun x => first x = claimed x)).card ≤ 7 := by
    have normalized : 32 + (Finset.univ.filter (fun x => first x = claimed x)).card ≤ 39 := by
      refine le_trans (le_of_eq ?_) limit
      apply congrArg₂ Nat.add
      · exact self.symm
      · apply congrArg Finset.card
        ext j
        simp
    omega
  exact (by omega : ¬ known.card ≤ 7) (enough.trans bound)

omit [DecidableEq Digest] in
/-- Except with the Goldilocks matrix separation loss, every extra column
fitting the same four coded responses as an eight-column subset also fits
the original interpolated rows there. Responses may depend on the matrix. -/
theorem final_source_extra_column_loss {Row : Type} [Fintype Row]
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks) (known : Finset (Fin 32))
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ (selected : known.powersetCard 8) (response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks)
        (j : Fin 32),
        (∀ i ∈ selected.val, ∀ lane, BlockEncoder.encode domain (response lane) i =
          StructuredOpening.combine (weights lane) word i) ∧
        (∀ lane, BlockEncoder.encode domain (response lane) j = StructuredOpening.combine (weights lane) word j) ∧
        (fun row => BlockEncoder.encode domain
          (ResponseCoefficients.sourceCandidate domain known word selected row) j) ≠ word j] ≤
      (1 : ENNReal)/2^227 := by
  refine (prEvent_mono _ _ _ ?_).trans (BalancedTwoOpeningColumns.final_candidate_weight_bound domain known word)
  rintro weights ⟨selected,response,j,subsetFits,extraFits,different⟩
  refine ⟨selected,j,different,?_⟩
  intro lane
  have coefficients := ResponseCoefficients.response_eq_aggregate_on_columns domain selected.val word
    (Finset.mem_powersetCard.mp selected.property).2 _ (weights lane) (response lane)
    (ResponseCoefficients.sourceCandidate_fits domain known word selected) (fun i hi => subsetFits i hi lane)
  have extra := extraFits lane
  rw [coefficients, ResponseCoefficients.encode_aggregate] at extra
  exact extra

open scoped Classical in
omit [DecidableEq Digest] in
/-- Outside the matrix separation event, every dense joint response has a dense
original source whose structured aggregation is exactly the returned message. -/
theorem final_source_dense_joint_lift {Row Test : Type} [Fintype Row]
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (structured : Test → Row → NativeFields.Goldilocks) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ (response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks)
        (claim : Test → Fin 8 → Fin 4 → NativeFields.Goldilocks) (hits : Finset (Fin 32)),
        16 ≤ hits.card ∧
        (∀ i ∈ hits, ∀ t, BlockEncoder.encode domain (response t) i = StructuredOpening.combine (weights t) word i) ∧
        (∀ i ∈ hits, ∀ t, BlockEncoder.encode domain (claim t) i = StructuredOpening.combine (structured t) word i) ∧
        ¬ ∃ messages : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks,
          (∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (messages row) i = word i row) ∧
          (∀ t, claim t = ResponseCoefficients.aggregate (structured t) messages)] ≤ (1 : ENNReal)/2^227 := by
  classical
  refine (prEvent_mono _ _ _ ?_).trans (final_source_extra_column_loss domain Finset.univ word)
  rintro weights ⟨response,claim,hits,dense,randomFits,structuredFits,noSource⟩
  obtain ⟨eight, inside, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ hits.card by omega)
  let selected : (Finset.univ : Finset (Fin 32)).powersetCard 8 :=
    ⟨eight, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, count⟩⟩
  let messages := ResponseCoefficients.sourceCandidate domain Finset.univ word selected
  have missing : ∃ j ∈ hits, (fun row => BlockEncoder.encode domain (messages row) j) ≠ word j := by
    by_contra! allFit
    apply noSource
    refine ⟨messages, fun i hi row => congrFun (allFit i hi) row, ?_⟩
    intro t
    exact ResponseCoefficients.response_eq_aggregate_on_columns domain eight word count messages
      (structured t) (claim t) (ResponseCoefficients.sourceCandidate_fits domain Finset.univ word selected)
      (fun i hi => structuredFits i (inside hi) t)
  obtain ⟨j,hj,different⟩ := missing
  exact ⟨selected,response,j,fun i hi => randomFits i (inside hi),randomFits j hj,different⟩

omit [DecidableEq Digest] in
/-- Dense original sources may coexist. Agreement of their native right folds
with the expected output bounds every incorrect dense response. -/
theorem final_source_threshold_wrong_fold {Row : Type} [Fintype Row] {size : ℕ}
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4) (cap : ℕ) (enough : 15 ≤ cap)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (structured : Fin 4 → Row → NativeFields.Goldilocks)
    (right : Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (expected : Fin 4 → NativeFields.Goldilocks)
    (correct : ∀ (messages : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks) (hits : Finset (Fin 32)),
      cap < hits.card → (∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (messages row) i = word i row) →
      MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (structured t) messages)) = expected) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ (response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks)
        (claim : Fin 4 → Fin size → NativeFields.Goldilocks) (hits : Finset (Fin 32)),
        cap < hits.card ∧
        (∀ i ∈ hits, ∀ t, BlockEncoder.encode domain (response t) i = StructuredOpening.combine (weights t) word i) ∧
        (∀ i ∈ hits, ∀ t, MatrixOpeningSecurity.encodeMessages (m := 8) domain claim t i =
          StructuredOpening.combine (structured t) word i) ∧ MatrixResponse.finishMessage right claim ≠ expected] ≤
      (1 : ENNReal)/2^227 := by
  refine (prEvent_mono _ _ _ ?_).trans (final_source_dense_joint_lift domain word structured)
  rintro weights ⟨response,claim,hits,dense,randomFits,structuredFits,wrong⟩
  refine ⟨response,fun t => RowLayout.padded (m := 8) (claim t),hits,(by omega),randomFits,structuredFits,?_⟩
  rintro ⟨messages,fits,same⟩
  apply wrong
  have recovered (t) := congrArg (RowLayout.recover capacity) (same t)
  simp only [RowLayout.recover_padded] at recovered
  exact (congrArg (MatrixResponse.finishMessage right) (funext recovered)).trans (correct messages hits dense fits)

omit [DecidableEq Digest] in
/-- Dense original sources may coexist. Agreement of their native right folds
with the expected output bounds every incorrect dense response. -/
theorem final_source_dense_wrong_fold {Row : Type} [Fintype Row] {size : ℕ}
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (structured : Fin 4 → Row → NativeFields.Goldilocks)
    (right : Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (expected : Fin 4 → NativeFields.Goldilocks)
    (correct : ∀ (messages : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks) (hits : Finset (Fin 32)),
      16 ≤ hits.card → (∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (messages row) i = word i row) →
      MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (structured t) messages)) = expected) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ (response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks)
        (claim : Fin 4 → Fin size → NativeFields.Goldilocks) (hits : Finset (Fin 32)),
        16 ≤ hits.card ∧
        (∀ i ∈ hits, ∀ t, BlockEncoder.encode domain (response t) i = StructuredOpening.combine (weights t) word i) ∧
        (∀ i ∈ hits, ∀ t, MatrixOpeningSecurity.encodeMessages (m := 8) domain claim t i =
          StructuredOpening.combine (structured t) word i) ∧ MatrixResponse.finishMessage right claim ≠ expected] ≤
      (1 : ENNReal)/2^227 := by
  refine (prEvent_mono _ _ _ ?_).trans (final_source_dense_joint_lift domain word structured)
  rintro weights ⟨response,claim,hits,dense,randomFits,structuredFits,wrong⟩
  refine ⟨response,fun t => RowLayout.padded (m := 8) (claim t),hits,dense,randomFits,structuredFits,?_⟩
  rintro ⟨messages,fits,same⟩
  apply wrong
  have recovered (t) := congrArg (RowLayout.recover capacity) (same t)
  simp only [RowLayout.recover_padded] at recovered
  exact (congrArg (MatrixResponse.finishMessage right) (funext recovered)).trans (correct messages hits dense fits)

open scoped Classical in
/-- Distinct coefficient tables obtained by interpolating eight columns
and retaining those that agree with at least sixteen original columns. -/
def denseTables {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) : Finset (Row → Fin 8 → Fin 4 → F) :=
  (Finset.univ.image (ResponseCoefficients.sourceCandidate (m := 8) domain Finset.univ word)).filter
    (fun table => ∃ hits : Finset (Fin 32), hits.card = 16 ∧
      ∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (table row) i = word i row)

omit [DecidableEq Digest] in
theorem mem_denseTables {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (table : Row → Fin 8 → Fin 4 → F)
    (hits : Finset (Fin 32)) (dense : 16 ≤ hits.card)
    (fits : ∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (table row) i = word i row) :
    table ∈ denseTables domain word := by
  classical
  obtain ⟨eight, sub, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ hits.card by omega)
  let selected : (Finset.univ : Finset (Fin 32)).powersetCard 8 :=
    ⟨eight, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, count⟩⟩
  obtain ⟨half, inside, sixteen⟩ := Finset.exists_subset_card_eq dense
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_image.mpr ⟨selected, Finset.mem_univ _, ?_⟩,
    half, sixteen, fun i hi => fits i (inside hi)⟩
  exact (ResponseCoefficients.existsUnique_source_on_columns domain eight word count).unique
    (ResponseCoefficients.sourceCandidate_fits domain Finset.univ word selected) (fun i hi => fits i (sub hi))

omit [DecidableEq Digest] in
/-- A reference fitting 24 original columns is the only dense candidate.
This includes words with up to eight corrupted columns. -/
theorem denseTables_eq_singleton {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (reference : Row → Fin 8 → Fin 4 → F)
    (known : Finset (Fin 32)) (many : 24 ≤ known.card)
    (fits : ∀ i ∈ known, ∀ row, BlockEncoder.encode domain (reference row) i = word i row) :
    denseTables domain word = {reference} := by
  classical
  apply Finset.ext
  intro candidate
  rw [Finset.mem_singleton]
  constructor
  · intro member
    obtain ⟨hits, sixteen, agrees⟩ := (Finset.mem_filter.mp member).2
    by_contra distinct
    have total := ResponseCoefficients.agreement_card_lt_of_distinct domain Finset.univ hits known word
      candidate reference distinct (Finset.subset_univ _) (Finset.subset_univ _) agrees fits
    rw [Finset.card_univ, Fintype.card_fin] at total
    omega
  · rintro rfl
    exact mem_denseTables domain word candidate known (by omega) fits

omit [DecidableEq Digest] in
/-- Within radius eight the decoder's fold equals the native fold of every
dense candidate, including tables with nonzero coefficients in padding. -/
theorem denseTables_fold_of_near {F Left : Type} [Field F] [DecidableEq F] [Fintype Left]
    {size : ℕ} (domain : Fin 32 ↪ F) (capacity : size ≤ 8*4)
    (word : Fin 32 → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (reference : (Left × Fin 4) → Fin 8 → Fin 4 → F)
    (near : hammingDist word (fun j row => BlockEncoder.encode domain (reference row) j) ≤ 8)
    (table : (Left × Fin 4) → Fin 8 → Fin 4 → F) (member : table ∈ denseTables domain word) :
    MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
      (ResponseCoefficients.aggregate (MatrixResponse.weights left t) table)) =
      matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity 8 word) := by
  classical
  let src := fun j row => BlockEncoder.encode domain (reference row) j
  let hits := Finset.univ.filter (fun j => word j = src j)
  have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun j => word j = src j)
  change hits.card + hammingDist word src = 32 at total
  change hammingDist word src ≤ 8 at near
  have only := denseTables_eq_singleton domain word reference hits (by omega)
    (fun i hi row => congrFun (Finset.mem_filter.mp hi).2.symm row)
  rw [only, Finset.mem_singleton] at member
  subst table
  have coded : CommonSource.RowsIn (BlockCode.code domain 8 4) src :=
    fun row => BlockEncoder.encode_mem_code domain (reference row)
  have decoded := CommonSource.decode_eq_of_nearby (BlockCode.code domain 8 4) 8
    (by rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin]; decide) word src coded near
  have enough : 8 ≤ Fintype.card (Fin 32) := by decide
  unfold MatrixOpeningSecurity.extract
  rw [decoded, ← MatrixResponse.finish_structured_eq_evaluation domain enough capacity left right src coded]
  simp only [src, ← ResponseCoefficients.encode_aggregate, MatrixResponse.finishEncoded,
    MatrixResponse.finishMessage]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  funext t
  unfold MatrixResponse.recoverResponse
  rw [ResponseCoefficients.decode_encode domain enough]

omit [DecidableEq Digest] in
private theorem denseTables_witness {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (table : Row → Fin 8 → Fin 4 → F)
    (member : table ∈ denseTables domain word) :
    ∃ hits : Finset (Fin 32), hits.card = 16 ∧
      ∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (table row) i = word i row :=
  by classical exact (Finset.mem_filter.mp member).2

omit [DecidableEq Digest] in
/-- An incorrect dense fold at the native decoding radius requires between
nine and sixteen original column disagreements, inclusive. -/
theorem wrong_dense_distance_band {F Left : Type} [Field F] [DecidableEq F] [Fintype Left]
    {size : ℕ} (domain : Fin 32 ↪ F) (capacity : size ≤ 8*4)
    (word : Fin 32 → (Left × Fin 4) → Fin 4 → F)
    (left : Left → Matrix (Fin 4) (Fin 4) F) (right : Fin size → Matrix (Fin 4) (Fin 4) F)
    (table : (Left × Fin 4) → Fin 8 → Fin 4 → F) (member : table ∈ denseTables domain word)
    (wrong : MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
      (ResponseCoefficients.aggregate (MatrixResponse.weights left t) table)) ≠
      matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity 8 word)) :
    let distance := hammingDist word (fun j row => BlockEncoder.encode domain (table row) j)
    9 ≤ distance ∧ distance ≤ 16 := by
  classical
  intro distance
  constructor
  · by_contra! short
    exact wrong (denseTables_fold_of_near domain capacity word left right table (by omega : distance ≤ 8) table member)
  · obtain ⟨hits, sixteen, fits⟩ := denseTables_witness domain word table member
    let source := fun j row => BlockEncoder.encode domain (table row) j
    have total := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
      (p := fun j => word j = source j)
    change _ + distance = 32 at total
    have subset : hits ⊆ Finset.univ.filter (fun j => word j = source j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (funext (fits j hj)).symm⟩
    have enough := Finset.card_le_card subset
    omega

omit [DecidableEq Digest] in
theorem denseTables_card {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) : (denseTables domain word).card ≤ 9 := by
  classical
  let tables := denseTables domain word
  have witness (t) (h : t ∈ tables) := (Finset.mem_filter.mp h).2
  let sets := fun t => if h : t ∈ tables then Classical.choose (witness t h) else ∅
  apply ResponseCoefficients.sixteen_column_table_count domain word tables sets
  · intro t ht
    simpa only [sets, dite_eq_left ht] using (Classical.choose_spec (witness t ht)).1
  · intro t ht
    simpa only [sets, dite_eq_left ht] using (Classical.choose_spec (witness t ht)).2

omit [DecidableEq Digest] in
/-- A 22-column fit leaves room for at most one distinct dense alternative.
Three such supports would occupy at least 33 of the 32 columns. -/
theorem denseTables_unique_alternative {F Row : Type} [Field F] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (reference a b : Row → Fin 8 → Fin 4 → F)
    (known : Finset (Fin 32)) (large : 22 ≤ known.card)
    (fits : ∀ i ∈ known, ∀ row, BlockEncoder.encode domain (reference row) i = word i row)
    (ha : a ∈ denseTables domain word) (hb : b ∈ denseTables domain word)
    (da : a ≠ reference) (db : b ≠ reference) : a = b := by
  classical
  by_contra different
  obtain ⟨A, sizeA, fitA⟩ := denseTables_witness domain word a ha
  obtain ⟨B, sizeB, fitB⟩ := denseTables_witness domain word b hb
  have overlap (x y : Row → Fin 8 → Fin 4 → F) (S T : Finset (Fin 32)) (apart : x ≠ y)
      (xs : ∀ i ∈ S, ∀ r, BlockEncoder.encode domain (x r) i = word i r)
      (ys : ∀ i ∈ T, ∀ r, BlockEncoder.encode domain (y r) i = word i r) : (S ∩ T).card ≤ 7 := by
    by_contra! many
    obtain ⟨eight, sub, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ (S ∩ T).card by omega)
    exact apart ((ResponseCoefficients.existsUnique_source_on_columns domain eight word count).unique
      (fun i hi => xs i (Finset.mem_inter.mp (sub hi)).1) (fun i hi => ys i (Finset.mem_inter.mp (sub hi)).2))
  have ar := overlap a reference A known da fitA fits
  have br := overlap b reference B known db fitB fits
  have ba := overlap b a B A (Ne.symm different) fitB fitA
  have cross : (B ∩ (A ∪ known)).card ≤ (B ∩ A).card + (B ∩ known).card := by
    rw [Finset.inter_union_distrib_left]
    exact Finset.card_union_le _ _
  have sizePair := Finset.card_union_add_card_inter A known
  have sizeAll := Finset.card_union_add_card_inter B (A ∪ known)
  have cap := Finset.card_le_univ (B ∪ (A ∪ known))
  rw [Fintype.card_fin] at cap
  omega

open scoped Classical in
omit [DecidableEq Digest] in
/-- Charge only wrong original tables, using each table's actual agreement
count. The table witnessing success can be selected after the draws. -/
theorem denseTables_wrong_draw_bound {F Row : Type} [Field F]
    [SampleableType (Fin 128 → Fin 32)] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (wrong : (Row → Fin 8 → Fin 4 → F) → Prop) :
    let fits := fun (table : Row → Fin 8 → Fin 4 → F) =>
      Finset.univ.filter (fun j => (fun row => BlockEncoder.encode domain (table row) j) = word j)
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∃ table, wrong table ∧ 16 ≤ (fits table).card ∧
      ∀ i, draw i ∈ fits table] ≤
      ∑ table ∈ (denseTables domain word).filter wrong, (((fits table).card : ENNReal)/32)^128 := by
  classical
  intro fits
  let family := (denseTables domain word).filter wrong
  have cover : ∀ draw : Fin 128 → Fin 32, (∃ table, wrong table ∧ 16 ≤ (fits table).card ∧
      ∀ i, draw i ∈ fits table) → ∃ table ∈ family, ∀ i, draw i ∈ fits table := by
    rintro draw ⟨table, bad, dense, passes⟩
    have member := mem_denseTables domain word table (fits table) dense
      (fun i hi row => congrFun (Finset.mem_filter.mp hi).2 row)
    exact ⟨table, Finset.mem_filter.mpr ⟨member,bad⟩, passes⟩
  refine (prEvent_mono _ _ _ cover).trans ((prEvent_exists_finset_le family _
    (fun table (draw : Fin 128 → Fin 32) => ∀ i, draw i ∈ fits table)).trans ?_)
  simp only [ColumnOpening.probability_all_draws_in, Fintype.card_fin, family, Nat.cast_ofNat, le_refl]

open scoped Classical in
omit [DecidableEq Digest] in
/-- A single wrong table fitting half the columns exhausts a strict 128-bit
budget for the original-table draw event on this fixed word. -/
theorem denseTables_wrong_draw_below_target_iff {F Row : Type} [Field F]
    [SampleableType (Fin 128 → Fin 32)] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) (wrong : (Row → Fin 8 → Fin 4 → F) → Prop) :
    let fits := fun (table : Row → Fin 8 → Fin 4 → F) =>
      Finset.univ.filter (fun j => (fun row => BlockEncoder.encode domain (table row) j) = word j)
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[∃ table, wrong table ∧ 16 ≤ (fits table).card ∧
      ∀ i, draw i ∈ fits table] < ((2 : ENNReal)^128)⁻¹ ↔
      ¬ ∃ table, wrong table ∧ 16 ≤ (fits table).card := by
  classical
  intro fits
  constructor
  · rintro below ⟨table, bad, dense⟩
    have passes := prEvent_mono ($ᵗ (Fin 128 → Fin 32) : ProbComp _)
      (fun draw => ∀ i, draw i ∈ fits table)
      (fun draw => ∃ t, wrong t ∧ 16 ≤ (fits t).card ∧ ∀ i, draw i ∈ fits t)
      (fun _ h => ⟨table,bad,dense,h⟩)
    rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin] at passes
    have half : ((2 : ENNReal)^128)⁻¹ = ((16 : ENNReal)/32)^128 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]
    rw [half] at below
    exact (not_lt_of_ge ((pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr dense) 32) 128).trans passes)) below
  · intro empty
    rw [prEvent_eq_zero_of_forall_not _ _ (fun _ ⟨t,h,n,_⟩ => empty ⟨t,h,n⟩)]
    exact ENNReal.inv_pos.mpr (by finiteness)

omit [DecidableEq Digest] in
/-- The chance that the sampled columns fit two different dense original
tables is bounded uniformly over the word and its full set of candidates. -/
theorem denseTables_ambiguous_draw_bound {F Row : Type} [Field F]
    [SampleableType (Fin 128 → Fin 32)] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin 32)}[
      ∃ a ∈ denseTables domain word, ∃ b ∈ denseTables domain word, a ≠ b ∧
        ∀ i row, BlockEncoder.encode domain (a row) (draw i) = BlockEncoder.encode domain (b row) (draw i)] ≤
      ((2 : ENNReal)^274)⁻¹ := by
  classical
  let tables := denseTables domain word
  let pairs := tables ×ˢ tables
  let passes := fun (p : (Row → Fin 8 → Fin 4 → F) × (Row → Fin 8 → Fin 4 → F)) (draw : Fin 128 → Fin 32) =>
    p.1 ≠ p.2 ∧ ∀ i row, BlockEncoder.encode domain (p.1 row) (draw i) = BlockEncoder.encode domain (p.2 row) (draw i)
  refine (prEvent_mono _ _ (fun draw => ∃ p ∈ pairs, passes p draw) ?_).trans
    ((prEvent_exists_finset_le_card_mul pairs _ passes (ε := ((7 : ENNReal)/32)^128) ?_).trans ?_)
  · rintro draw ⟨a,ha,b,hb,distinct,agree⟩
    refine ⟨(a,b), ?_, distinct, agree⟩
    change (a,b) ∈ tables ×ˢ tables
    simp only [Finset.mem_product]
    exact ⟨ha,hb⟩
  · intro p _
    let common := Finset.univ.filter (fun j => ∀ row, BlockEncoder.encode domain (p.1 row) j =
      BlockEncoder.encode domain (p.2 row) j)
    by_cases distinct : p.1 ≠ p.2
    · have few : common.card ≤ 7 := by
        by_contra! large
        obtain ⟨eight, sub, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ common.card by omega)
        apply distinct
        exact (ResponseCoefficients.existsUnique_source_on_columns domain eight
          (fun j row => BlockEncoder.encode domain (p.2 row) j) count).unique
          (fun i hi => (Finset.mem_filter.mp (sub hi)).2) (fun _ _ _ => rfl)
      refine (prEvent_mono _ _ (fun draw => ∀ i, draw i ∈ common)
        (fun _ h i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2 i⟩)).trans ?_
      rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
      exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr few) _) _
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => distinct h.1)).le.trans bot_le
  · have small := denseTables_card domain word
    have count : pairs.card ≤ 81 := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul small small
    refine (mul_le_mul' (Nat.cast_le.mpr count) le_rfl).trans ?_
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [show (274 : ℕ) = 137 + 137 by decide, pow_add]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div, ENNReal.toReal_inv]

open scoped Classical in
omit [DecidableEq Digest] in
/-- Two fresh ordered draws from the same word rarely fit distinct dense
tables, even when both table witnesses are selected after both draws. -/
theorem denseTables_switch_bound {F Row : Type} [Field F]
    [SampleableType (Fin 128 → Fin 32)] (domain : Fin 32 ↪ F)
    (word : Fin 32 → Row → Fin 4 → F) :
    let fits := fun (t : Row → Fin 8 → Fin 4 → F) =>
      Finset.univ.filter fun j => ∀ r, BlockEncoder.encode domain (t r) j = word j r
    let sample := do
      let first ← $ᵗ (Fin 128 → Fin 32)
      let second ← $ᵗ (Fin 128 → Fin 32)
      pure (first, second)
    Pr{let draws ← sample}[∃ a ∈ denseTables domain word, ∃ b ∈ denseTables domain word,
      a ≠ b ∧ (∀ i, draws.1 i ∈ fits a) ∧ (∀ i, draws.2 i ∈ fits b)] ≤ (1 : ENNReal)/2^173 := by
  classical
  intro fits sample
  let tables := denseTables domain word
  let pairs := tables ×ˢ tables
  let passes := fun (p : (Row → Fin 8 → Fin 4 → F) × (Row → Fin 8 → Fin 4 → F))
    (draws : (Fin 128 → Fin 32) × (Fin 128 → Fin 32)) =>
      p.1 ≠ p.2 ∧ (∀ i, draws.1 i ∈ fits p.1) ∧ (∀ i, draws.2 i ∈ fits p.2)
  refine (prEvent_mono sample _ (fun draws => ∃ p ∈ pairs, passes p draws) ?_).trans
    ((prEvent_exists_finset_le_card_mul pairs sample passes
      (ε := (BalancedTwoOpeningColumns.balanced 32 25 128 : ENNReal)) ?_).trans ?_)
  · rintro draws ⟨a, ha, b, hb, ok⟩
    refine ⟨(a,b), ?_, ok⟩
    change (a,b) ∈ tables ×ˢ tables
    simp only [Finset.mem_product]
    exact ⟨ha,hb⟩
  · intro p _
    by_cases diff : p.1 ≠ p.2
    · have limit := ResponseCoefficients.agreement_card_lt_of_distinct domain Finset.univ (fits p.1) (fits p.2)
        word p.1 p.2 diff (Finset.subset_univ _) (Finset.subset_univ _)
        (fun _ h => (Finset.mem_filter.mp h).2) (fun _ h => (Finset.mem_filter.mp h).2)
      simp only [Finset.card_univ, Fintype.card_fin] at limit
      have size : (fits p.1).card ≤ 32 := by simpa using Finset.card_le_univ (fits p.1)
      have size₂ : (fits p.2).card ≤ 32 := by simpa using Finset.card_le_univ (fits p.2)
      unfold sample
      apply le_trans (prEvent_bind_le_prEvent_mul_of_forall_le _ _ (fun first => ∀ i, first i ∈ fits p.1) _
        (ε := (((fits p.2).card : ENNReal)/32)^128) ?_ ?_)
      · rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
        refine le_trans ?_ (BalancedTwoOpeningColumns.pair_ennreal 32 25 (32-(fits p.1).card) 128
          (by decide) (by decide) (by omega))
        apply mul_le_mul'
        · apply pow_le_pow_left'
          exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
        · apply pow_le_pow_left'
          exact ENNReal.div_le_div_right (Nat.cast_le.mpr (by omega)) _
      · intro first hit
        simp only [passes, prEvent_norm]
        refine (prEvent_mono _ _ (fun draw => ∀ i, draw i ∈ fits p.2) (fun _ h => h.2.2)).trans ?_
        simp only [ColumnOpening.probability_all_draws_in, Fintype.card_fin, Nat.cast_ofNat, le_refl]
      · intro first missed
        simp only [passes, prEvent_norm, missed, false_and, and_false, prEvent_false]
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => diff h.1)).le.trans bot_le
  · have count : pairs.card ≤ 81 := by
      rw [Finset.card_product]
      exact Nat.mul_le_mul (denseTables_card domain word) (denseTables_card domain word)
    refine (mul_le_mul' (Nat.cast_le.mpr count) (ENNReal.coe_le_coe.mpr BalancedTwoOpeningColumns.final_source_rate)).trans ?_
    push_cast [ENNReal.coe_div]
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]

open scoped Classical in
omit [DecidableEq Digest] in
/-- The result NTT and extraction may each select an arbitrary table after
both draws. If their opened payloads agree at shared positions, the two
native presentations give the same increment outside the overlap exception. -/
theorem result_extraction_increment_disagreement {front suffix : ℕ}
    [SampleableType (Fin 128 → Fin 32)] (domain : Fin 32 ↪ ZMod q) (capacity : 2^suffix ≤ 8*4) :
    let physical := fun (t : (Fin (2^front) × Fin 4) → Fin 8 → Fin 4 → ZMod q) left right lane =>
      RowLayout.recover capacity (t (left,lane)) right
    let sample : ProbComp ((Fin 128 → Fin 32) × (Fin 128 → Fin 32)) := do
      let first ← $ᵗ (Fin 128 → Fin 32)
      let second ← $ᵗ (Fin 128 → Fin 32)
      pure (first, second)
    Pr{let draws ← sample}[
      ∃ a b, (∀ i j, draws.1 i = draws.2 j → ∀ row,
        BlockEncoder.encode domain (a row) (draws.1 i) = BlockEncoder.encode domain (b row) (draws.2 j)) ∧
        PackedCipherSource.ofRows (c := c) (lanes := 2) (PaddedSourceAddress.logical (1+c) (physical a)) ≠
          PackedCipherSource.unpack (c := c) (lanes := 2) (PaddedSourceAddress.logical (c+1) (physical b))] ≤
      (1 : ENNReal)/2^135 := by
  classical
  intro physical sample
  have coverage : Pr{let draws ← sample}[(Finset.univ.image draws.1 ∩ Finset.univ.image draws.2).card < 8] ≤
      (1 : ENNReal)/2^135 := by
    simpa only [sample, prEvent_norm] using BalancedTwoOpeningColumns.final_shared_draws_coverage
  refine (prEvent_mono sample _ _ ?_).trans coverage
  rintro ⟨first, second⟩ ⟨a, b, agree, different⟩
  by_contra! enough
  obtain ⟨eight, inside, count⟩ := Finset.exists_subset_card_eq enough
  have fitOnEight p (hp : p ∈ eight) row :
      BlockEncoder.encode domain (a row) p = BlockEncoder.encode domain (b row) p := by
    obtain ⟨left, right⟩ := Finset.mem_inter.mp (inside hp)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp left
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp right
    change first i = p at hi
    change second j = p at hj
    change ∀ i j, first i = second j → ∀ row, BlockEncoder.encode domain (a row) (first i) = BlockEncoder.encode domain (b row) (second j) at agree
    simpa only [hi,hj] using agree i j (hi.trans hj.symm) row
  have same := (ResponseCoefficients.existsUnique_source_on_columns domain eight
    (fun p row => BlockEncoder.encode domain (b row) p) count).unique fitOnEight (fun _ _ _ => rfl)
  apply different
  rw [same]
  unfold PackedCipherSource.ofRows
  rw [PaddedSourceAddress.logical_reindex]

open OracleSpec OracleComp BinaryTree in
open scoped Classical in
/-- Both draws are returned by one checkpoint run. Their joint law may be
arbitrary; only the actual overlap event and the single execution's history
charge enter the increment-disagreement bound. -/
theorem authenticated_increment_disagreement {front suffix : ℕ}
    [SampleableType Digest] [Fintype Digest] {ι : Type} {baseSpec : OracleSpec ι}
    (impl : QueryImpl baseSpec ProbComp) (enc : MerkleOracle.Encoding Input Digest (List (ZMod q)))
    (dummy : Digest) (domain : Fin 32 ↪ ZMod q) (capacity : 2^suffix ≤ 8*4)
    (program : OracleComp (CheckpointExecution.Spec baseSpec Cfg Input Digest)
      ((Fin 128 → Fin 32) × (Fin 128 → Fin 32))) :
    let shape := RecordedSourceCoherence.Shape Cfg 5
    let run := (simulateQ (CheckpointExecution.handler impl enc dummy shape) program).run (CheckpointExecution.empty shape)
    let physical := fun (t : (Fin (2^front) × Fin 4) → Fin 8 → Fin 4 → ZMod q) left right lane =>
      RowLayout.recover capacity (t (left,lane)) right
    Pr{let o ← run}[∃ (tag : Cfg) (first second : RecordedSourceCoherence.Snapshot Input Digest Cfg 5 tag)
        (a b : (Fin (2^front) × Fin 4) → Fin 8 → Fin 4 → ZMod q),
      ⟨tag,first⟩ ∈ o.2.checkpoints.checkpoints ∧ ⟨tag,second⟩ ∈ o.2.checkpoints.checkpoints ∧
      first.root = second.root ∧
      (∀ i row, BlockEncoder.encode domain (a row) (o.1.1 i) =
        InteractiveAuthenticatedOpening.word enc dummy (fun _ : Cfg => 5) tag first (o.1.1 i) row) ∧
      (∀ i row, BlockEncoder.encode domain (b row) (o.1.2 i) =
        InteractiveAuthenticatedOpening.word enc dummy (fun _ : Cfg => 5) tag second (o.1.2 i) row) ∧
      PackedCipherSource.ofRows (c := c) (lanes := 2) (PaddedSourceAddress.logical (1+c) (physical a)) ≠
        PackedCipherSource.unpack (c := c) (lanes := 2) (PaddedSourceAddress.logical (c+1) (physical b))] ≤
      Pr{let o ← run}[(Finset.univ.image o.1.1 ∩ Finset.univ.image o.1.2).card < 8] +
        ExpectedHazard.charge (CheckpointExecution.handler impl enc dummy shape) (CheckpointCollision.loss baseSpec shape)
          program (CheckpointExecution.empty shape) := by
  classical
  intro shape run physical
  let few := fun (o : ((Fin 128 → Fin 32) × (Fin 128 → Fin 32)) × CheckpointExecution.State
    (Input := Input) (Digest := Digest) shape) => (Finset.univ.image o.1.1 ∩ Finset.univ.image o.1.2).card < 8
  let bad := fun (o : ((Fin 128 → Fin 32) × (Fin 128 → Fin 32)) × CheckpointExecution.State
    (Input := Input) (Digest := Digest) shape) => CheckpointCollision.Bad shape o.2
  refine (prEvent_mono_of_support run _ (fun o => few o ∨ bad o) ?_).trans
    ((prEvent_or_le run few bad).trans (add_le_add le_rfl
      (CheckpointCollision.failure_from_empty_le_charge impl enc dummy shape program)))
  rintro o supported ⟨tag, first, second, a, b, hfirst, hsecond, root, fitA, fitB, different⟩
  by_contra! neither
  have safe := CheckpointCollision.safe_empty enc dummy shape
  have audited := CheckpointExecution.audited_run impl enc dummy shape program _
    ⟨safe.1.1, fun _ => safe.1.2.2⟩ o supported
  have clear : o.2.failed = false := by
    cases h : o.2.failed
    · rfl
    · exact False.elim (neither.2 (Or.inl h))
  have words := RecordedSourceCoherence.word_eq_of_stable (front := front) (b := 4)
    enc dummy o.2 (audited.2 clear) tag first second hfirst hsecond root
  have enough : 8 ≤ (Finset.univ.image o.1.1 ∩ Finset.univ.image o.1.2).card := Nat.le_of_not_gt neither.1
  obtain ⟨eight, sub, count⟩ := Finset.exists_subset_card_eq enough
  have fit p (hp : p ∈ eight) row :
      BlockEncoder.encode domain (a row) p = BlockEncoder.encode domain (b row) p := by
    obtain ⟨left, right⟩ := Finset.mem_inter.mp (sub hp)
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp left
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp right
    have ha := fitA i row
    have hb := fitB j row
    rw [hi, words] at ha
    rw [hj] at hb
    exact ha.trans hb.symm
  have same := (ResponseCoefficients.existsUnique_source_on_columns domain eight
    (fun p row => BlockEncoder.encode domain (b row) p) count).unique fit (fun _ _ _ => rfl)
  apply different
  rw [same]
  unfold PackedCipherSource.ofRows
  rw [PaddedSourceAddress.logical_reindex]

open OracleSpec OracleComp BinaryTree in
/-- The extraction ZeroCheck runs once. Its truthful subclaim may refer to
any dense table of the checkpoint, selected after seeing the challenges. -/
theorem denseTables_false_extraction {Payload : Type} {dimension front suffix : ℕ}
    [SampleableType Digest] [SampleableType (ZMod q)]
    [SampleableType (Fin 4 → ZMod q)] [SampleableType (Fin c → ZMod q)]
    [SampleableType (PackedZeroReduction.Points (ZMod q) c 4)]
    [SampleableType (Fin 4 → Fin 4 → ZMod q)]
    [SampleableType (Fin 4 → ((Fin 4 → ZMod q) × ZMod q))]
    (domain : Fin 32 ↪ ZMod q) (word : Fin 32 → (Fin (2^front) × Fin 4) → Fin 4 → ZMod q)
    (capacity : 2^suffix ≤ 8*4)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (hashShape : Cfg → Skeleton)
    (firstSmall : (2*4-1)*2+1 ≤ q) (roundSmall : (2*4-1)*3+1 ≤ q)
    (enough : 2*4 ≤ (2*4-1)*2+1)
    (prover : KeySwitchExtractionSoundness.Prover q c 4 Cfg Input Digest Memory)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) hashShape)
    (shape : dimension ≤ 2^(c+2)) (positive : 0 < dimension)
    (acc : NativeBlindRotation.Cipher q (2^(c+2))) (output : NativePublic.Ciphertext q dimension) :
    let increment := fun (table : (Fin (2^front) × Fin 4) → Fin 8 → Fin 4 → ZMod q) =>
      PackedCipherSource.unpack (lanes := 2) (PaddedSourceAddress.logical (c+1)
        (fun left right lane => RowLayout.recover capacity (table (left,lane)) right))
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy hashShape)
      (KeySwitchExtractionSoundness.program (lanes := 2) firstSmall roundSmall enough prover)).run state}[
      ∃ table ∈ denseTables domain word, ¬CanonicalKeySwitch.Extraction shape acc (increment table) output ∧
        PackedZeroOracle.TruthfulResult (NativePackedInterpolation.nodes q (enough.trans firstSmall))
          PBSHadamard.arity PBSHadamard.coefficient PBSHadamard.indices
          (KeySwitchExtraction.tables (c := c) (lanes := 2) positive acc (increment table) output) outcome.1] ≤
      9 * arithmetic q c 2 := by
  classical
  intro increment
  apply le_trans (prEvent_exists_finset_le_card_mul (denseTables domain word) _ _
    (ε := KeySwitchExtractionSoundness.error q c 4) ?_)
  · simp only [arithmetic, KeySwitchExtractionSoundness.error, ZMod.card]
    exact mul_le_mul' (Nat.cast_le.mpr (denseTables_card domain word)) le_rfl
  · intro table _
    by_cases wrong : ¬CanonicalKeySwitch.Extraction shape acc (increment table) output
    · exact (prEvent_mono _ _ _ (fun _ h => h.2)).trans (KeySwitchExtractionSoundness.miss_bound (lanes := 2)
        enc dummy hashShape firstSmall roundSmall enough prover state shape positive acc (increment table) output wrong)
    · exact (prEvent_eq_zero_of_forall_not _ _ (fun _ h => wrong h.1)).le.trans bot_le

open OracleSpec OracleComp BinaryTree in
/-- Every candidate satisfying the full signed product identities yields the same
increment. A false public output therefore incurs only one extraction arithmetic
error, including when the candidate and product stage are selected afterwards. -/
theorem denseTables_product_wrong_output {Payload : Type} {dimension front suffix levels dc dw : ℕ}
    [SampleableType Digest] [SampleableType (ZMod q)]
    [SampleableType (Fin 4 → ZMod q)] [SampleableType (Fin c → ZMod q)]
    [SampleableType (PackedZeroReduction.Points (ZMod q) c 4)]
    [SampleableType (Fin 4 → Fin 4 → ZMod q)]
    [SampleableType (Fin 4 → ((Fin 4 → ZMod q) × ZMod q))]
    (domain : Fin 32 ↪ ZMod q) (word : Fin 32 → (Fin (2^front) × Fin 4) → Fin 4 → ZMod q)
    (capacity : 2^suffix ≤ 8*4)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (hashShape : Cfg → Skeleton)
    (firstSmall : (2*4-1)*2+1 ≤ q) (roundSmall : (2*4-1)*3+1 ≤ q)
    (enough : 2*4 ≤ (2*4-1)*2+1)
    (prover : KeySwitchExtractionSoundness.Prover q c 4 Cfg Input Digest Memory)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) hashShape)
    (shape : dimension ≤ 2^(c+2)) (positive : 0 < dimension)
    (acc : NativeBlindRotation.Cipher q (2^(c+2))) (output : NativePublic.Ciphertext q dimension)
    (psi : ZMod q) (primitive : IsPrimitiveRoot psi (2^(c+2+1))) (bits : ℕ)
    (radixLarge : 1 < 2^bits) (radixSmall : 2^bits < q) (radixEnough : q-1 < (2^bits)^levels)
    (key : NativeKeySwitch.Key q (2^(c+2)) levels)
    (wrong : output ≠ NativeKeySwitch.extract shape (CanonicalKeySwitch.switch bits key acc)) :
    let physical := fun (table : (Fin (2^front) × Fin 4) → Fin 8 → Fin 4 → ZMod q) left right lane =>
      RowLayout.recover capacity (table (left,lane)) right
    let increment := fun table => PackedCipherSource.unpack (lanes := 2) (PaddedSourceAddress.logical (c+1) (physical table))
    let length : 2^c*4 = 2^(c+2) := (Nat.pow_add 2 c 2).symm
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy hashShape)
      (KeySwitchExtractionSoundness.program (lanes := 2) firstSmall roundSmall enough prover)).run state}[
      ∃ table ∈ denseTables domain word, (∃ arrays : PackedSumcheckExecution.Tables (ZMod q) (PBSHadamard.Factor levels) (1+c) 4,
          PBSHadamard.Relation arrays ∧
          (∃ (registry : DecompositionBlindRotation.Registry q levels dc dw)
            (address : Fin (2^(c+2)) → MatrixFold.Cube dc × Fin dw)
            (coefficients : Fin levels → PackedNTTBinding.Table q (1+c) 4),
            DecompositionBlindRotation.project registry address DecompositionLinear.input = -(acc false) ∧
            DecompositionLinear.Relation ((2^bits : ℕ) : ZMod q) registry ∧
            (∀ i, RadixCanonicity.LookupAt q (2^bits) registry (address i).1 (address i).2) ∧
            (∀ half level, PackedNTTBinding.row length (coefficients level) (half,()) =
              DecompositionBlindRotation.project registry address (DecompositionLinear.digit level)) ∧
            ∀ level, PackedNTT.Relation length psi (NTTCompression.sourceRows c 1 (coefficients level))
              (NTTCompression.sourceRows c 1 (arrays (.inl (level,false))))) ∧
          DecodedEvaluationKey.key (c+2) psi primitive (fun level half =>
            PackedNTTBinding.row length (arrays (.inl (level,true))) (half,())) = key ∧
          PackedNTT.Relation length psi (NTTCompression.sourceRows c 1 (PaddedSourceAddress.logical (1+c) (physical table)))
            (NTTCompression.sourceRows c 1 (arrays (.inr ())))) ∧
        PackedZeroOracle.TruthfulResult (NativePackedInterpolation.nodes q (enough.trans firstSmall))
          PBSHadamard.arity PBSHadamard.coefficient PBSHadamard.indices
          (KeySwitchExtraction.tables (c := c) (lanes := 2) positive acc (increment table) output) outcome.1] ≤
      arithmetic q c 2 := by
  intro physical increment length
  have bound := KeySwitchExtractionSoundness.wrong_output_bound (c := c) (lanes := 2)
    enc dummy hashShape firstSmall roundSmall enough prover state bits key shape positive acc
    (CanonicalKeySwitch.increment bits key (acc false)) output rfl wrong
  refine (prEvent_mono _ _ _ ?_).trans (bound.trans_eq ?_)
  · rintro outcome ⟨table, _, ⟨arrays, relation, ⟨registry, address, coefficients, input, linear, lookup, sources, transforms⟩, keyEq, transformed⟩, truthful⟩
    let stage := KeySwitchSourceConstraints.stage length arrays
    have resultRows (half : Bool) : PackedNTTBinding.row length
        (PaddedSourceAddress.logical (1+c) (physical table)) (half,()) = increment table half := by
      unfold PackedNTTBinding.row
      rw [PackedCipherSource.flatten_rows (lanes := 2)]
      unfold PackedCipherSource.ofRows
      rw [PaddedSourceAddress.logical_reindex]
    have digits := KeySwitchSourceConstraints.digit_bindings length psi primitive bits radixLarge radixSmall
      radixEnough (le_refl levels) registry address (acc false) input linear lookup coefficients arrays
      (fun half level => sources half level) transforms
    have keys (half : Bool) (level : Fin levels) : BlindRotationNTT.transform (c+2) psi (key level half) =
        PackedNTTBinding.row length (arrays (.inl (level,true))) (half,()) := by
      rw [← keyEq]
      exact DecodedEvaluationKey.key_transform _ _ _ _ _ _
    have checked : PackedKeySwitchStage.Holds psi bits key (acc false) (increment table) stage :=
      ⟨relation, digits, keys, KeySwitchSourceConstraints.result_bindings length psi primitive _ _ arrays resultRows transformed⟩
    rwa [PackedKeySwitchStage.increment_of_holds psi primitive bits key (acc false)
      (increment table) stage checked] at truthful
  · simp only [KeySwitchExtractionSoundness.error, arithmetic, ZMod.card]

omit [DecidableEq Digest] in
theorem denseTables_goldilocks_extraction_rate :
    9 * arithmetic NativeFields.goldilocksModulus 8 2 ≤ ((2 : ENNReal)^231)⁻¹ := by
  refine (mul_le_mul' (le_refl (9 : ENNReal)) goldilocks_arithmetic).trans ?_
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_pow]

open OracleSpec OracleComp BinaryTree in
/-- Complete opening arithmetic under agreement of the native folds of all dense original sources. -/
theorem final_source_executed_goldilocks_threshold {Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4) (radius cap : ℕ) (enough : 15 ≤ cap)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (correct : ∀ (messages : (Left × Fin 4) → Fin 8 → Fin 4 → NativeFields.Goldilocks),
      ∀ hits : Finset (Fin 32), cap < hits.card →
      (∀ i ∈ hits, ∀ row, BlockEncoder.encode domain (messages row) i = word i row) →
      MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights left t) messages)) = matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)) :
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse outcome.1.1] ≤
      (1 : ENNReal)/2^227 + ((cap : ENNReal)/32)^128 := by
  classical
  refine (final_source_executed_threshold_charge domain capacity radius cap word left right testResponse structuredResponse
    enc dummy shape ($ᵗ _) respond next state).trans (add_le_add ?_ le_rfl)
  have bound := final_source_threshold_wrong_fold domain capacity cap enough word (MatrixResponse.weights left) right _
    correct
  refine (prEvent_mono _ _ _ ?_).trans ((AdaptiveResponse.event_le _ _ _).trans bound)
  rintro ⟨matrix, response, cache⟩ ⟨wrong,dense⟩
  refine ⟨fun t => RowLayout.padded (m := 8) (testResponse matrix response t),
    structuredResponse matrix response, _, dense, ?_, ?_, wrong⟩
  · intro i hi t
    exact (congrArg Prod.fst ((Finset.mem_filter.mp hi).2 t)).symm
  · intro i hi t
    exact (congrArg Prod.snd ((Finset.mem_filter.mp hi).2 t)).symm

open OracleSpec OracleComp BinaryTree in
/-- Uniform radius-eight opening bound without a premise about candidate folds. -/
theorem final_source_executed_goldilocks_radius_eight {Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    :
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity 8 word left right testResponse structuredResponse outcome.1.1] ≤
      (1 : ENNReal)/2^227 + ((23 : ENNReal)/32)^128 := by
  classical
  apply final_source_executed_goldilocks_threshold domain capacity 8 23 (by decide)
    word left right testResponse structuredResponse enc dummy shape respond next state
  intro table hits many fits
  let source := fun j row => BlockEncoder.encode domain (table row) j
  have sub : hits ⊆ Finset.univ.filter (fun j => word j = source j) := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (funext (fits j hj)).symm⟩
  have count := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun j => word j = source j)
  change _ + hammingDist word source = 32 at count
  have sizeBound := Finset.card_le_card sub
  exact denseTables_fold_of_near domain capacity word left right table
    (by omega : hammingDist word source ≤ 8) table (mem_denseTables domain word table hits (by omega) fits)

open OracleSpec OracleComp BinaryTree in
/-- Complete opening arithmetic under agreement of the native folds of all dense original sources. -/
theorem final_source_executed_goldilocks_fold {Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (correct : ∀ (messages : (Left × Fin 4) → Fin 8 → Fin 4 → NativeFields.Goldilocks),
      messages ∈ denseTables domain word →
      MatrixResponse.finishMessage right (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights left t) messages)) = matrixEvaluation left right (MatrixOpeningSecurity.extract domain capacity radius word)) :
    Pr{let outcome ← (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) respond ($ᵗ (Fin 128 → Fin (2^5))) next)).run state}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius word left right testResponse structuredResponse outcome.1.1] ≤
      (1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹ := by
  classical
  refine (final_source_executed_dense_charge domain capacity radius word left right testResponse structuredResponse
    enc dummy shape ($ᵗ _) respond next state).trans (add_le_add ?_ le_rfl)
  have bound := final_source_dense_wrong_fold domain capacity word (MatrixResponse.weights left) right _
    (fun messages hits dense fits => correct messages (mem_denseTables domain word messages hits dense fits))
  refine (prEvent_mono _ _ _ ?_).trans ((AdaptiveResponse.event_le _ _ _).trans bound)
  rintro ⟨matrix, response, cache⟩ ⟨wrong,dense⟩
  refine ⟨fun t => RowLayout.padded (m := 8) (testResponse matrix response t),
    structuredResponse matrix response, _, dense, ?_, ?_, wrong⟩
  · intro i hi t
    exact (congrArg Prod.fst ((Finset.mem_filter.mp hi).2 t)).symm
  · intro i hi t
    exact (congrArg Prod.snd ((Finset.mem_filter.mp hi).2 t)).symm

open OracleSpec OracleComp BinaryTree in
/-- Average the executed opening over prior histories, charging a bad
candidate fold at the time the source and query weights become fixed. -/
theorem final_source_history_goldilocks_fold {History Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4) (radius : ℕ)
    (word : History → Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : History → Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : History → Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : History → (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : History → CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (prior : ProbComp History) :
    let opening := fun h => (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) (respond h) ($ᵗ (Fin 128 → Fin (2^5))) (next h))).run (state h)
    Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> opening h)}[
      SharedMatrixSampling.ArithmeticBad domain capacity radius (word pair.1) (left pair.1) (right pair.1)
        (testResponse pair.1) (structuredResponse pair.1) pair.2.1.1] ≤
      Pr{let h ← prior}[∃ messages ∈ denseTables domain (word h),
        MatrixResponse.finishMessage (right h) (fun t => RowLayout.recover capacity
          (ResponseCoefficients.aggregate (MatrixResponse.weights (left h) t) messages)) ≠
        matrixEvaluation (left h) (right h) (MatrixOpeningSecurity.extract domain capacity radius (word h))] +
        ((1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹) := by
  classical
  intro opening
  apply prEvent_bind_le_prEvent_add prior
  intro h good
  rw [prEvent_map]
  exact final_source_executed_goldilocks_fold domain capacity radius (word h) (left h) (right h)
    (testResponse h) (structuredResponse h) enc dummy shape (respond h) (next h) (state h)
    (fun table ht => by_contra fun wrong => good ⟨table,ht,wrong⟩)

open OracleSpec OracleComp BinaryTree in
/-- Charge the uniform opening rate only on reached histories admitting a wrong dense fold. -/
theorem final_source_reached_history_radius_eight {History Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : History → Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : History → Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : History → Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : History → (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : History → CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (prior : ProbComp History) (reached : History → Prop) :
    let opening := fun h => (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) (respond h) ($ᵗ (Fin 128 → Fin (2^5))) (next h))).run (state h)
    let bad := fun h => ∃ messages ∈ denseTables domain (word h),
      MatrixResponse.finishMessage (right h) (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights (left h) t) messages)) ≠
      matrixEvaluation (left h) (right h) (MatrixOpeningSecurity.extract domain capacity 8 (word h))
    Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> opening h)}[
      reached pair.1 ∧ SharedMatrixSampling.ArithmeticBad domain capacity 8 (word pair.1) (left pair.1) (right pair.1)
        (testResponse pair.1) (structuredResponse pair.1) pair.2.1.1] ≤
      Pr{let h ← prior}[reached h ∧ bad h] * ((1 : ENNReal)/2^227 + ((23 : ENNReal)/32)^128) +
      Pr{let h ← prior}[reached h ∧ ¬bad h] * ((1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹) := by
  classical
  intro opening bad
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite, prEvent_eq_tsum_ite,
    ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
  apply ENNReal.tsum_le_tsum
  intro h
  rw [prEvent_map]
  by_cases active : reached h
  swap
  · simp only [active, false_and, prEvent_false, ite_false, mul_zero, zero_mul, zero_add, le_refl]
  simp only [active, true_and]
  by_cases event : bad h
  · simp only [event, ite_true, not_true_eq_false, ite_false, zero_mul, add_zero]
    exact mul_le_mul' le_rfl (final_source_executed_goldilocks_radius_eight domain capacity (word h)
      (left h) (right h) (testResponse h) (structuredResponse h) enc dummy shape (respond h) (next h) (state h))
  · simp only [event, ite_false, not_false_eq_true, ite_true, zero_mul, zero_add]
    exact mul_le_mul' le_rfl (final_source_executed_goldilocks_fold domain capacity 8 (word h)
      (left h) (right h) (testResponse h) (structuredResponse h) enc dummy shape (respond h) (next h) (state h)
      (fun table ht => by_contra fun wrong => event ⟨table,ht,wrong⟩))

open OracleSpec OracleComp BinaryTree in
/-- Charge the uniform opening rate only on histories admitting a wrong dense fold. -/
theorem final_source_history_radius_eight {History Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : History → Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : History → Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : History → Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : History → (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : History → CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (prior : ProbComp History) :
    let opening := fun h => (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) (respond h) ($ᵗ (Fin 128 → Fin (2^5))) (next h))).run (state h)
    let bad := fun h => ∃ messages ∈ denseTables domain (word h),
      MatrixResponse.finishMessage (right h) (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights (left h) t) messages)) ≠
      matrixEvaluation (left h) (right h) (MatrixOpeningSecurity.extract domain capacity 8 (word h))
    Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> opening h)}[
      SharedMatrixSampling.ArithmeticBad domain capacity 8 (word pair.1) (left pair.1) (right pair.1)
        (testResponse pair.1) (structuredResponse pair.1) pair.2.1.1] ≤
      Pr{let h ← prior}[bad h] * ((1 : ENNReal)/2^227 + ((23 : ENNReal)/32)^128) +
      Pr{let h ← prior}[¬bad h] * ((1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹) := by
  simpa only [true_and] using final_source_reached_history_radius_eight domain capacity word left right
    testResponse structuredResponse enc dummy shape respond next state prior (fun _ => True)

omit [DecidableEq Digest] in
/-- With the native history bound, the remaining stages can use up to
31/64 of the total 128-bit error budget. -/
theorem radius_eight_composed_budget {bad good remaining : ENNReal}
    (rare : bad ≤ ((2 : ENNReal)^68)⁻¹) (mass : good ≤ 1)
    (other : remaining ≤ 31 / (2 : ENNReal)^134) :
    remaining + (bad * ((1 : ENNReal)/2^227 + ((23 : ENNReal)/32)^128) +
      good * ((1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹)) < ((2 : ENNReal)^128)⁻¹ := by
  refine lt_of_le_of_lt (add_le_add other (add_le_add (mul_le_mul' rare le_rfl) (mul_le_mul' mass le_rfl))) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

omit [DecidableEq Digest] in
/-- A 68-bit bound on reaching a wrong dense fold suffices for this one
opening to fit a 128-bit budget at its native query count. -/
theorem radius_eight_history_budget {bad good : ENNReal}
    (rare : bad ≤ ((2 : ENNReal)^68)⁻¹) (mass : good ≤ 1) :
    bad * ((1 : ENNReal)/2^227 + ((23 : ENNReal)/32)^128) +
      good * ((1 : ENNReal)/2^227 + ((2 : ENNReal)^139)⁻¹) < ((2 : ENNReal)^128)⁻¹ := by
  simpa only [zero_add] using radius_eight_composed_budget rare mass
    (show (0 : ENNReal) ≤ 31 / (2 : ENNReal)^134 from bot_le)

open OracleSpec OracleComp BinaryTree in
/-- Account for the Goldilocks field tests and executed opening on histories passing the preceding verifier. -/
theorem goldilocks_reached_history_composed {History Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : History → Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : History → Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : History → Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : History → (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : History → CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (prior : ProbComp History) (reached : History → Prop) (remaining : ENNReal) (other : remaining ≤ 31 / (2 : ENNReal)^134) :
    let opening := fun h => (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) (respond h) ($ᵗ (Fin 128 → Fin (2^5))) (next h))).run (state h)
    let bad := fun h => ∃ messages ∈ denseTables domain (word h),
      MatrixResponse.finishMessage (right h) (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights (left h) t) messages)) ≠
      matrixEvaluation (left h) (right h) (MatrixOpeningSecurity.extract domain capacity 8 (word h))
    Pr{let h ← prior}[reached h ∧ bad h] ≤ ((2 : ENNReal)^68)⁻¹ →
    remaining + arithmetic NativeFields.goldilocksModulus 8 2 +
      Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> opening h)}[
        reached pair.1 ∧ SharedMatrixSampling.ArithmeticBad domain capacity 8 (word pair.1) (left pair.1) (right pair.1)
          (testResponse pair.1) (structuredResponse pair.1) pair.2.1.1] < ((2 : ENNReal)^128)⁻¹ := by
  intro opening bad rare
  have bound := final_source_reached_history_radius_eight domain capacity word left right testResponse structuredResponse
    enc dummy shape respond next state prior reached
  have mass : Pr{let h ← prior}[reached h ∧ ¬bad h] ≤ 1 := prEvent_le_one _
  refine lt_of_le_of_lt (add_le_add (add_le_add other goldilocks_arithmetic)
    (bound.trans (add_le_add (mul_le_mul' rare le_rfl) (mul_le_mul' mass le_rfl)))) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  norm_num

open OracleSpec OracleComp BinaryTree in
/-- Account for the Goldilocks field tests and executed opening under the same remaining-stage budget. -/
theorem goldilocks_history_composed {History Left Response Result Payload : Type} [SampleableType Digest] 
    [Fintype Left] {size : ℕ} [SampleableType (Fin 128 → Fin (2^5))]
    [SampleableType NativeFields.Goldilocks] [SampleableType ((Left × Fin 4) → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks)]
    (domain : Fin (2^5) ↪ NativeFields.Goldilocks) (capacity : size ≤ 8*4)
    (word : History → Fin (2^5) → (Left × Fin 4) → Fin 4 → NativeFields.Goldilocks)
    (left : History → Left → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks) (right : History → Fin size → Matrix (Fin 4) (Fin 4) NativeFields.Goldilocks)
    (testResponse structuredResponse : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) → Response → Fin 4 → Fin size → NativeFields.Goldilocks)
    (enc : MerkleOracle.Encoding Input Digest Payload) (dummy : Digest) (shape : Cfg → Skeleton)
    (respond : History → (Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Response)
    (next : History → (((Fin 4 → (Left × Fin 4) → NativeFields.Goldilocks) × Response) × (Fin 128 → Fin (2^5))) →
      OracleComp (CheckpointExecution.Spec unifSpec Cfg Input Digest) Result)
    (state : History → CheckpointExecution.State (Input := Input) (Digest := Digest) shape)
    (prior : ProbComp History) (remaining : ENNReal) (other : remaining ≤ 31 / (2 : ENNReal)^134) :
    let opening := fun h => (simulateQ (CheckpointExecution.handler (QueryImpl.ofLift unifSpec ProbComp) enc dummy shape)
      (InteractiveSampling.complete ($ᵗ _) (respond h) ($ᵗ (Fin 128 → Fin (2^5))) (next h))).run (state h)
    let bad := fun h => ∃ messages ∈ denseTables domain (word h),
      MatrixResponse.finishMessage (right h) (fun t => RowLayout.recover capacity
        (ResponseCoefficients.aggregate (MatrixResponse.weights (left h) t) messages)) ≠
      matrixEvaluation (left h) (right h) (MatrixOpeningSecurity.extract domain capacity 8 (word h))
    Pr{let h ← prior}[bad h] ≤ ((2 : ENNReal)^68)⁻¹ →
    remaining + arithmetic NativeFields.goldilocksModulus 8 2 +
      Pr{let pair ← (prior >>= fun h => (Prod.mk h) <$> opening h)}[
        SharedMatrixSampling.ArithmeticBad domain capacity 8 (word pair.1) (left pair.1) (right pair.1)
          (testResponse pair.1) (structuredResponse pair.1) pair.2.1.1] < ((2 : ENNReal)^128)⁻¹ := by
  simpa only [true_and] using goldilocks_reached_history_composed domain capacity word left right testResponse
    structuredResponse enc dummy shape respond next state prior (fun _ => True) remaining other

open scoped Classical in
omit [DecidableEq Digest] in
/-- If no coded source fits sixteen original columns, a dense fit after the
four random projections already costs the matrix separation probability. -/
theorem final_source_no_dense_original {Row : Type} [Fintype Row]
    [SampleableType NativeFields.Goldilocks] [SampleableType (Row → NativeFields.Goldilocks)]
    [SampleableType (Fin 4 → Row → NativeFields.Goldilocks)]
    (domain : Fin 32 ↪ NativeFields.Goldilocks)
    (word : Fin 32 → Row → Fin 4 → NativeFields.Goldilocks)
    (sparse : ∀ messages : Row → Fin 8 → Fin 4 → NativeFields.Goldilocks,
      (Finset.univ.filter (fun j => (fun row => BlockEncoder.encode domain (messages row) j) = word j)).card < 16) :
    Pr{let weights ← $ᵗ (Fin 4 → Row → NativeFields.Goldilocks)}[
      ∃ response : Fin 4 → Fin 8 → Fin 4 → NativeFields.Goldilocks,
        16 ≤ (Finset.univ.filter (fun j => ∀ lane, BlockEncoder.encode domain (response lane) j =
          StructuredOpening.combine (weights lane) word j)).card] ≤ (1 : ENNReal)/2^227 := by
  classical
  refine (prEvent_mono _ _ _ ?_).trans (final_source_extra_column_loss domain Finset.univ word)
  rintro weights ⟨response, dense⟩
  let hits := Finset.univ.filter (fun j => ∀ lane, BlockEncoder.encode domain (response lane) j =
    StructuredOpening.combine (weights lane) word j)
  change 16 ≤ hits.card at dense
  obtain ⟨eight, inside, count⟩ := Finset.exists_subset_card_eq (show 8 ≤ hits.card by omega)
  let selected : (Finset.univ : Finset (Fin 32)).powersetCard 8 :=
    ⟨eight, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, count⟩⟩
  let messages := ResponseCoefficients.sourceCandidate domain Finset.univ word selected
  have missing : ∃ j ∈ hits, (fun row => BlockEncoder.encode domain (messages row) j) ≠ word j := by
    by_contra! allFit
    have sub : hits ⊆ Finset.univ.filter (fun j => (fun row => BlockEncoder.encode domain (messages row) j) = word j) :=
      fun j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _, allFit j hj⟩
    exact (not_lt_of_ge (dense.trans (Finset.card_le_card sub))) (sparse messages)
  obtain ⟨j, hj, different⟩ := missing
  exact ⟨selected,response,j,fun _ hi => (Finset.mem_filter.mp (inside hi)).2,
    (Finset.mem_filter.mp hj).2,different⟩

open scoped Classical in
omit [DecidableEq Digest] in
/-- At most nine distinct complete response arrays agree on sixteen common
columns, regardless of how many random and structured lanes they contain. -/
theorem final_source_joint_list_size {F Test : Type} [Field F] [DecidableEq F]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Test → Fin 4 → F)
    (candidates : Finset (Fin (2^5) → Test → Fin 4 → F))
    (coded : ∀ w ∈ candidates, ∀ t, (fun x => w x t) ∈ BlockCode.code domain 8 4)
    (fits : ∀ w ∈ candidates, 16 ≤ (Finset.univ.filter fun x => raw x = w x).card) :
    candidates.card ≤ 9 := by
  classical
  by_contra! many
  let select : Fin 10 ↪ candidates :=
    (Fin.castLEEmb (show 10 ≤ candidates.card by omega)).trans
      (Fintype.equivFinOfCardEq (Fintype.card_coe candidates)).symm.toEmbedding
  have pick (i : Fin 10) := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ.filter fun x => raw x = (select i).val x))
    (show (∅ : Finset (Fin 32)).card ≤ 16 by decide) (fits _ (select i).property)
  choose sets _ inside size using pick
  apply ten_column_sets sets size
  intro i j distinct
  have different : (select i).val ≠ (select j).val :=
    fun h => distinct (select.injective (Subtype.ext h))
  have witness : ∃ t, (fun x => (select i).val x t) ≠ (fun x => (select j).val x t) := by
    by_contra! same
    apply different
    funext x t
    exact congrFun (same t) x
  obtain ⟨t, unequal⟩ := witness
  have dist := Code.minDist_le_dist (coded _ (select i).property t) (coded _ (select j).property t) unequal
  rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at dist
  have agree := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun x => (select i).val x t = (select j).val x t)
  change _ + hammingDist (fun x => (select i).val x t) (fun x => (select j).val x t) = 32 at agree
  have subset : sets i ∩ sets j ⊆ Finset.univ.filter (fun x => (select i).val x t = (select j).val x t) := by
    intro x hx
    obtain ⟨left, right⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      congrFun ((Finset.mem_filter.mp (inside i left)).2.symm.trans (Finset.mem_filter.mp (inside j right)).2) t⟩
  have small {a b : ℕ} (sum : a + b = 32) (far : 25 ≤ b) : a ≤ 7 := by omega
  exact (Finset.card_le_card subset).trans (small agree dist)

omit [DecidableEq Digest] in
/-- Eight agreeing columns determine a codeword. Counting eight-column subsets
bounds the number of candidates at each agreement threshold. -/
theorem final_source_subset_packing {F : Type} [Field F] [DecidableEq F]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Fin 4 → F)
    (candidates : Finset (Fin (2^5) → Fin 4 → F)) (threshold : ℕ)
    (coded : ∀ w ∈ candidates, w ∈ BlockCode.code domain 8 4)
    (fits : ∀ w ∈ candidates, threshold ≤ (Finset.univ.filter fun x => raw x = w x).card) :
    candidates.card * threshold.choose 8 ≤ Nat.choose 32 8 := by
  classical
  let hits := fun (w : Fin 32 → Fin 4 → F) => Finset.univ.filter fun x => raw x = w x
  let sets := fun w => (hits w).powersetCard 8
  have disjoint : (candidates : Set _).PairwiseDisjoint sets := by
    intro a ha b hb different
    apply Finset.disjoint_left.mpr
    intro t left right
    obtain ⟨subA, size⟩ := Finset.mem_powersetCard.mp left
    obtain ⟨subB, _⟩ := Finset.mem_powersetCard.mp right
    have sub : t ⊆ Finset.univ.filter (fun x => a x = b x) := by
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (subA hx)).2.symm.trans (Finset.mem_filter.mp (subB hx)).2⟩
    have lower := Finset.card_le_card sub
    have dist := Code.minDist_le_dist (coded a ha) (coded b hb) different
    rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at dist
    have part := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
      (p := fun x => a x = b x)
    change _ + hammingDist a b = 32 at part
    have seven {a b : ℕ} (partition : a + b = 32) (far : 25 ≤ b) : a ≤ 7 := by omega
    have impossible := lower.trans (seven part dist)
    omega
  have contained : candidates.biUnion sets ⊆ (Finset.univ : Finset (Fin 32)).powersetCard 8 := by
    intro t ht
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp ht
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp hw).2⟩
  have upper := Finset.card_le_card contained
  rw [Finset.card_biUnion disjoint, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at upper
  refine le_trans ?_ upper
  simpa only [Finset.sum_const, smul_eq_mul] using Finset.sum_le_sum
    (s := candidates) (f := fun _ => threshold.choose 8) (g := fun w => (sets w).card)
    (fun w hw => by simpa only [sets, Finset.card_powersetCard] using Nat.choose_le_choose 8 (fits w hw))

omit [DecidableEq Digest] in
/-- Union over all coded responses in an agreement band, including responses
selected after seeing the shared draw. Only the received word must be fixed. -/
private theorem final_source_counted_band {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Fin 4 → F) (floor cap count : ℕ)
    (listBound : ∀ candidates : Finset (Fin (2^5) → Fin 4 → F),
      (∀ w ∈ candidates, w ∈ BlockCode.code domain 8 4) →
      (∀ w ∈ candidates, floor ≤ (Finset.univ.filter fun x => raw x = w x).card) →
      candidates.card ≤ count) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      let agreements := (Finset.univ.filter fun x => raw x = w x).card
      floor ≤ agreements ∧ agreements ≤ cap ∧ ColumnOpening.Agrees raw w draw] ≤
      (count : ENNReal) * ((cap : ENNReal)/32)^128 := by
  classical
  let agreements := fun (w : Fin (2^5) → Fin 4 → F) => Finset.univ.filter fun x => raw x = w x
  let candidates := Finset.univ.filter fun w => w ∈ BlockCode.code domain 8 4 ∧
    floor ≤ (agreements w).card ∧ (agreements w).card ≤ cap
  have specs (w : candidates) := (Finset.mem_filter.mp w.property).2
  have small := listBound candidates
    (fun w hw => (specs ⟨w, hw⟩).1) (fun w hw => (specs ⟨w, hw⟩).2.1)
  let event := fun (w : candidates) (draw : Fin 128 → Fin (2^5)) => ∀ i, draw i ∈ agreements w
  have point (w : candidates) : Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[event w draw] ≤
      ((cap : ENNReal)/32)^128 := by
    unfold event
    rw [ColumnOpening.probability_all_draws_in, Fintype.card_fin]
    exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr (specs w).2.2) _) _
  have union := prEvent_exists_le_card_mul ($ᵗ (Fin 128 → Fin (2^5)) : ProbComp _) event point
  rw [Fintype.card_coe] at union
  refine (prEvent_mono _ _ _ ?_).trans (union.trans (mul_le_mul' (by exact_mod_cast small) le_rfl))
  rintro draw ⟨w, coded, lo, hi, passed⟩
  exact ⟨⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, coded, lo, hi⟩⟩,
    fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, passed i⟩⟩

omit [DecidableEq Digest] in
/-- Union over all coded responses in an agreement band, including responses
selected after seeing the shared draw. Only the received word must be fixed. -/
theorem final_source_band_probability {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Fin 4 → F) (cap : ℕ) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      let agreements := (Finset.univ.filter fun x => raw x = w x).card
      16 ≤ agreements ∧ agreements ≤ cap ∧ ColumnOpening.Agrees raw w draw] ≤
      9 * ((cap : ENNReal)/32)^128 :=
  final_source_counted_band domain raw 16 cap 9 (final_source_list_size domain raw)

omit [DecidableEq Digest] in
theorem final_source_middle_band {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))]
    (domain : Fin (2^5) ↪ F) (raw : Fin (2^5) → Fin 4 → F) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      let agreements := (Finset.univ.filter fun x => raw x = w x).card
      13 ≤ agreements ∧ agreements ≤ 14 ∧ ColumnOpening.Agrees raw w draw] ≤
      ((2 : ENNReal)^139)⁻¹ := by
  refine (final_source_counted_band domain raw 13 14 8172 ?_).trans ?_
  · intro candidates coded fits
    have pack := final_source_subset_packing domain raw candidates 13 coded fits
    change candidates.card * 1287 ≤ 10518300 at pack
    omega
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- A candidate attaining the maximum agreement at radius r must cover all r errors.
Eight common errors suffice to determine that candidate before the draw. -/
theorem final_source_maximal_alternative {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (raw reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4)
    (r : ℕ) (eight : 8 ≤ r) (close : hammingDist raw reference ≤ r) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      w ≠ reference ∧ 7 + r ≤ (Finset.univ.filter fun x => raw x = w x).card ∧
        ColumnOpening.Agrees raw w draw] ≤ (((7 + r : ℕ) : ENNReal)/32)^128 := by
  classical
  let agree := fun (a b : Fin 32 → Fin 4 → F) => Finset.univ.filter fun x => a x = b x
  let errors := Finset.univ.filter fun x => raw x ≠ reference x
  have small : errors.card ≤ r := close
  have pair {a b : Fin 32 → Fin 4 → F} (ha : a ∈ BlockCode.code domain 8 4)
      (hb : b ∈ BlockCode.code domain 8 4) (diff : a ≠ b) : (agree a b).card ≤ 7 := by
    have dist := Code.minDist_le_dist ha hb diff
    rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at dist
    have partition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
      (p := fun x => a x = b x)
    change (agree a b).card + hammingDist a b = 32 at partition
    omega
  have cover {w} (hw : w ∈ BlockCode.code domain 8 4) (diff : w ≠ reference)
      (dense : 7 + r ≤ (agree raw w).card) : errors ⊆ agree raw w ∧ r ≤ errors.card ∧ (agree raw w).card ≤ 7 + r := by
    have sub : agree raw w \ errors ⊆ agree w reference := by
      intro x hx
      obtain ⟨hit, clean⟩ := Finset.mem_sdiff.mp hx
      have same : raw x = reference x := by simpa [errors] using clean
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hit).2.symm.trans same⟩
    have outside := (Finset.card_le_card sub).trans (pair hw coded diff)
    have part := Finset.card_sdiff_add_card_inter (agree raw w) errors
    have inside := Finset.card_le_card (Finset.inter_subset_right (s₁ := agree raw w) (s₂ := errors))
    have full := Finset.eq_of_subset_of_card_le (Finset.inter_subset_right (s₁ := agree raw w) (s₂ := errors))
      (by omega)
    exact ⟨full ▸ Finset.inter_subset_left, by omega, by omega⟩
  by_cases existsDense : ∃ w ∈ BlockCode.code domain 8 4, w ≠ reference ∧ 7 + r ≤ (agree raw w).card
  · obtain ⟨candidate, member, diff, dense⟩ := existsDense
    obtain ⟨covers, count, cap⟩ := cover member diff dense
    have fixed := ColumnOpening.probability_all_draws_in (agree raw candidate) 128
    rw [Fintype.card_fin] at fixed
    refine (prEvent_mono _ _ _ ?_).trans (fixed.le.trans
      (pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr cap) _) _))
    · rintro draw ⟨w, hw, different, enough, passed⟩
      have same : w = candidate := by
        by_contra distinct
        have other := (cover hw different enough).1
        have common : errors ⊆ agree w candidate := by
          intro x hx
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (other hx)).2.symm.trans (Finset.mem_filter.mp (covers hx)).2⟩
        have bound := (Finset.card_le_card common).trans (pair hw member distinct)
        omega
      subst w
      exact fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, passed i⟩
  · refine (prEvent_eq_zero_of_forall_not _ _ ?_).le.trans bot_le
    rintro draw ⟨w, member, diff, dense, _⟩
    exact existsDense ⟨w, member, diff, dense⟩

omit [DecidableEq Digest] in
/-- A reference codeword within nine errors forces every distinct candidate
with sixteen agreements to match all nine errors. This determines that alternative uniquely. -/
theorem final_source_dense_alternative {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (raw reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4)
    (close : hammingDist raw reference ≤ 9) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      w ≠ reference ∧ 16 ≤ (Finset.univ.filter fun x => raw x = w x).card ∧
        ColumnOpening.Agrees raw w draw] ≤ ((2 : ENNReal)^128)⁻¹ := by
  apply (final_source_maximal_alternative domain raw reference coded 9 (by decide) close).trans
  change ((16 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^128)⁻¹
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- A reference codeword within eight errors forces every distinct candidate
with fifteen agreements to match all eight errors. This determines that alternative uniquely. -/
theorem final_source_radius_eight_maximal {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (raw reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4)
    (close : hammingDist raw reference ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      w ≠ reference ∧ 15 ≤ (Finset.univ.filter fun x => raw x = w x).card ∧
        ColumnOpening.Agrees raw w draw] ≤ ((2 : ENNReal)^139)⁻¹ := by
  apply (final_source_maximal_alternative domain raw reference coded 8 (by decide) close).trans
  change ((15 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- With an eight-error reference the response may be chosen after seeing all
columns. The three agreement ranges together cost at most 2^-137. -/
theorem final_source_adaptive_near {F : Type} [Field F] [DecidableEq F] [Fintype F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (raw reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4)
    (close : hammingDist raw reference ≤ 8) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[∃ w ∈ BlockCode.code domain 8 4,
      w ≠ reference ∧ ColumnOpening.Agrees raw w draw] ≤ ((2 : ENNReal)^137)⁻¹ := by
  classical
  have few := ColumnOpening.too_few_known_draws_le (Finset.univ : Finset (Fin (2^5))) 12 128 (by simp)
  simp only [Finset.univ_inter, ColumnOpening.missBound, Finset.card_univ, Fintype.card_fin] at few
  have low : (225792840 : ENNReal) * ((12 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^139)⁻¹ := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]
  have mid := final_source_middle_band domain raw
  have high := final_source_radius_eight_maximal domain raw reference coded close
  have union := (prEvent_or_le _ _ _).trans (add_le_add (few.trans low)
    ((prEvent_or_le _ _ _).trans (add_le_add mid high)))
  refine (prEvent_mono _ _ _ ?_).trans (union.trans ?_)
  · rintro draw ⟨w, member, different, passes⟩
    let hits := Finset.univ.filter fun x => raw x = w x
    by_cases small : hits.card ≤ 12
    · left
      apply le_trans (Finset.card_le_card (t := hits) ?_) small
      intro x hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, passes k⟩
    · by_cases medium : hits.card ≤ 14
      · exact Or.inr (Or.inl ⟨w, member, (by omega : 13 ≤ hits.card), medium, passes⟩)
      · exact Or.inr (Or.inr ⟨w, member, different, (by omega : 15 ≤ hits.card), passes⟩)
  · apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
    norm_num

omit [DecidableEq Digest] in
/-- Except with probability 2^-258, a single set of 128 drawn columns determines
at most one fitting final-source codeword, even if both candidates are chosen after the draws. -/
theorem final_source_ambiguous_draws {F : Type} [Field F] [DecidableEq F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F) :
    Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[
      ∃ left ∈ BlockCode.code domain 8 4, ∃ right ∈ BlockCode.code domain 8 4,
        left ≠ right ∧ ColumnOpening.Agrees left right draw] ≤ ((2 : ENNReal)^258)⁻¹ := by
  classical
  have count := ColumnOpening.too_few_known_draws_le (Finset.univ : Finset (Fin (2^5))) 7 128
    (by simp)
  refine (prEvent_mono _ _ _ ?_).trans (count.trans ?_)
  · rintro draw ⟨left, leftC, right, rightC, different, agrees⟩
    let seen := Finset.univ.image draw
    have dist := Code.minDist_le_dist leftC rightC different
    rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at dist
    have missing : hammingDist left right ≤ (Finset.univ \ seen).card := by
      apply Finset.card_le_card
      intro j member
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro inside
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp inside
      exact (Finset.mem_filter.mp member).2 (agrees k)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ seen), Finset.card_univ, Fintype.card_fin] at missing
    rw [Finset.univ_inter]
    change seen.card ≤ 7
    omega
  · simp only [ColumnOpening.missBound, Finset.card_univ, Fintype.card_fin]
    change (3365856 : ENNReal) * ((7 : ENNReal)/32)^128 ≤ ((2 : ENNReal)^258)⁻¹
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    rw [show (258 : ℕ) = 129+129 from rfl, pow_add]
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_pow]

omit [DecidableEq Digest] in
/-- The column test's far-case loss is attained. Changing nine columns of
any reference puts the word outside every radius-eight ball, yet the
reference still passes on precisely the draws from the remaining 23 columns. -/
theorem final_source_far_witness {F : Type} [Field F] [DecidableEq F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4) :
    ∃ raw, (∀ w ∈ BlockCode.code domain 8 4, 8 < hammingDist raw w) ∧
      Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[ColumnOpening.Agrees raw reference draw] =
        ((23 : ENNReal)/32)^128 := by
  classical
  let errors := (Finset.univ : Finset (Fin (2^5))).filter fun j => j.val < 9
  have nine : errors.card = 9 := by decide
  let raw := fun j (i : Fin 4) => if j ∈ errors then reference j i + 1 else reference j i
  have hit (j) : raw j = reference j ↔ j ∉ errors := by
    constructor
    · intro same bad
      have entry := congrFun same (0 : Fin 4)
      simp [raw, bad] at entry
    · intro clean
      funext i
      simp [raw, clean]
  have distance : hammingDist raw reference = 9 := by
    change (Finset.univ.filter fun j => raw j ≠ reference j).card = 9
    have eq : (Finset.univ.filter fun j => raw j ≠ reference j) = errors := by
      ext j
      simp [hit]
    rw [eq, nine]
  refine ⟨raw, ?_, ?_⟩
  · intro w member
    by_cases same : w = reference
    · simp [same, distance]
    · have far := CommonSource.falseResponse_distance (BlockCode.code domain 8 4) 9
        raw reference w coded member (Ne.symm same) distance.le
      rw [BlockCode.minDist domain 8 4 (by decide), Fintype.card_fin] at far
      omega
  · have prob := ColumnOpening.probability_all_draws_in (Finset.univ \ errors) 128
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ errors), Finset.card_univ,
      Fintype.card_fin, nine] at prob
    refine (prEvent_congr _ _ _ ?_).trans prob
    intro draw
    simp [ColumnOpening.Agrees, hit]

omit [DecidableEq Digest] in
/-- In the one-row decoder the far witness selects the zero fallback. A
nonzero reference therefore differs from the decoded row on every draw,
including every draw on which its column opening passes. -/
theorem final_source_fallback_disagreement {F : Type} [Field F] [DecidableEq F]
    [SampleableType (Fin 128 → Fin (2^5))] (domain : Fin (2^5) ↪ F)
    (reference : Fin (2^5) → Fin 4 → F) (coded : reference ∈ BlockCode.code domain 8 4)
    (nonzero : reference ≠ 0) :
    ∃ word : Fin (2^5) → Unit → Fin 4 → F,
      Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[
        reference ≠ (fun j => CommonSource.decode (BlockCode.code domain 8 4) 8 word j ()) ∧
        ColumnOpening.Agrees (fun j => word j ()) reference draw] = ((23 : ENNReal)/32)^128 := by
  classical
  obtain ⟨raw, far, prob⟩ := final_source_far_witness domain reference coded
  let word := fun j (_ : Unit) => raw j
  have outside : ¬ ∃ source, CommonSource.RowsIn (BlockCode.code domain 8 4) source ∧
      hammingDist word source ≤ 8 := by
    rintro ⟨source, member, close⟩
    exact (not_le.mpr (far _ (member ())))
      ((CommonSource.row_distance_le word source ()).trans close)
  have fallback := CommonSource.decode_fallback (BlockCode.code domain 8 4) 8 word outside
  refine ⟨word, ?_⟩
  simp only [fallback]
  change Pr{let draw ← $ᵗ (Fin 128 → Fin (2^5))}[reference ≠ 0 ∧ ColumnOpening.Agrees raw reference draw] = _
  exact (prEvent_congr _ _ _ (fun _ => ⟨And.right, fun h => ⟨nonzero, h⟩⟩)).trans prob

omit [DecidableEq Digest] in
/-- At 32 columns and message dimension eight, every admissible decoding radius
leaves at least 23 columns outside a minimum far-case disagreement set. -/
theorem final_source_opening_floor {F L : Type} [Field F] [DecidableEq F] [Fintype F]
    [Field L] [DecidableEq L] [Algebra F L] (domain : Fin (2^5) ↪ F) (queries r : ℕ)
    (admissible : 3*r < PCSParameters.distance 5 8) :
    ((23 : ENNReal) / 32)^queries ≤
      JointMatrixOpening.error (K := L) (m := 8) (b := 4) (queries := queries) domain r := by
  rw [PCSParameters.error_eq]
  apply le_trans _ (le_add_left le_rfl)
  apply le_trans _ (le_max_right _ (PCSParameters.miss 5 queries (r+1)))
  unfold PCSParameters.miss
  apply pow_le_pow_left'
  change (23 : ENNReal) / 32 ≤ ((32 - (r+1) : ℕ) : ENNReal) / 32
  apply ENNReal.div_le_div_right
  norm_num [PCSParameters.distance] at admissible
  exact_mod_cast (show 23 ≤ 32 - (r+1) by omega)

omit [DecidableEq Digest] in
theorem final_source_floor_above_62_bits : ((2 : ENNReal)^62)⁻¹ < ((23 : ENNReal) / 32)^128 := by
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_inv]

omit [DecidableEq Digest] in
/-- A necessary quota for this opening estimate alone to reach 2^-128. -/
theorem final_source_queries_needed {F L : Type} [Field F] [DecidableEq F] [Fintype F]
    [Field L] [DecidableEq L] [Algebra F L] (domain : Fin (2^5) ↪ F) (queries r : ℕ)
    (admissible : 3*r < PCSParameters.distance 5 8)
    (within : JointMatrixOpening.error (K := L) (m := 8) (b := 4) (queries := queries) domain r ≤
      ((2 : ENNReal)^128)⁻¹) : 269 ≤ queries := by
  by_contra! short
  have floor := (final_source_opening_floor (L := L) domain queries r admissible).trans within
  have monotone : ((23 : ENNReal)/32)^268 ≤ ((23 : ENNReal)/32)^queries :=
    pow_le_pow_right_of_le_one' (by rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by norm_num))]; norm_num) (by omega)
  have strict : ((2 : ENNReal)^128)⁻¹ < ((23 : ENNReal)/32)^268 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_pow, ENNReal.toReal_div, show (268 : ℕ) = 134+134 from rfl, pow_add]
    norm_num [ENNReal.toReal_inv, ENNReal.toReal_pow]
  exact (not_lt_of_ge (monotone.trans floor)) strict

omit [DecidableEq Digest] in
/-- Exact quota threshold for the Goldilocks extraction arithmetic and joint
coefficient opening at radius eight, for a single 32-column source. -/
theorem goldilocks_final_source_quota {L : Type} [Field L] [DecidableEq L]
    [Algebra (ZMod NativeFields.goldilocksModulus) L]
    (domain : Fin (2^5) ↪ ZMod NativeFields.goldilocksModulus) (queries : ℕ) :
    arithmetic NativeFields.goldilocksModulus 8 2 +
      JointMatrixOpening.error (K := L) (m := 8) (b := 4) (queries := queries) domain 8 ≤
      ((2 : ENNReal)^128)⁻¹ ↔ 269 ≤ queries := by
  constructor
  · intro bounded
    exact final_source_queries_needed domain queries 8 (by decide) ((le_add_left le_rfl).trans bounded)
  · intro enough
    rw [PCSParameters.error_eq, ZMod.card]
    unfold PCSParameters.error PCSParameters.miss
    change arithmetic NativeFields.goldilocksModulus 8 2 +
      (25 / (NativeFields.goldilocksModulus : ENNReal)^4 +
        max (((15 : ENNReal)/32)^queries) (((23 : ENNReal)/32)^queries)) ≤ _
    rw [max_eq_right (pow_le_pow_left' (ENNReal.div_le_div_right (by norm_num : (15 : ENNReal) ≤ 23) _) _)]
    have monotone : ((23 : ENNReal)/32)^queries ≤ ((23 : ENNReal)/32)^269 :=
      pow_le_pow_right_of_le_one' (by
        rw [ENNReal.div_le_iff_le_mul (.inl (by norm_num)) (.inl (by norm_num))]
        norm_num) enough
    refine (add_le_add goldilocks_arithmetic (add_le_add le_rfl monotone)).trans ?_
    unfold NativeFields.goldilocksModulus
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_pow,
      ENNReal.toReal_div, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    rw [show (269 : ℕ) = 134+135 from rfl, pow_add]
    norm_num

/-- Native first/round arithmetic errors plus the original coefficient opening. -/
def rate (memory : Memory) : ENNReal :=
  arithmetic q c lanes +
  (([()]).map (fun factor => JointMatrixOpening.error (K := K) (m := ((base memory).code factor).m) (b := 2^lanes)
    (queries := ((base memory).code factor).queries) ((base memory).domain factor) (radius memory factor))).sum

section
open OracleSpec OracleComp BinaryTree RetainedPaddedExtraction
variable {Before : Type} {d dimension : ℕ}
  [SampleableType Digest] [SampleableType (ZMod q)]
  [SampleableType (Fin (2^lanes) → ZMod q)] [SampleableType (Fin c → ZMod q)]
  [SampleableType (PackedZeroReduction.Points (ZMod q) c (2^lanes))]
  [SampleableType (Fin (2^lanes) → Fin (2^lanes) → ZMod q)]
  [SampleableType (Fin (2^lanes) → ((Fin (2^lanes) → ZMod q) × ZMod q))]

/-- Weight the native extraction rate by the actual predecessor law. A
comparison that skips extraction contributes zero to the safe error. -/
theorem selected_weighted_bound
    (base : Before → Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := c) (lanes := lanes)
      (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory) (CommitMemory := CommitMemory) (heights := H))
    [∀ before memory factor, NeZero ((base before memory).code factor).m]
    [∀ before memory factor, SampleableType (InteractiveAuthenticatedOpening.TestMatrix (ZMod q) (2^((base before memory).code factor).front) (2^lanes))]
    [∀ before memory factor, SampleableType (Fin ((base before memory).code factor).queries → Fin (2^H ((base before memory).tag factor)))]
    [∀ before memory factor, SampleableType ((Fin (2^((base before memory).code factor).front) × Fin (2^lanes)) → K)]
    (get : Before → Option (Bool × Memory))
    (state : Before → CheckpointExecution.State (Input := Input) (Digest := Digest) (AmbientMatrixSource.Shape H))
    (enc : MerkleOracle.Encoding Input Digest (List (ZMod q))) (family : PackedPBSOriginalReferences.Family d)
    (positive : 0 < dimension)
    (acc : Before → Memory → ((Unit → Digest) × CommitMemory) → NativeBlindRotation.Cipher q (2^(c+lanes)))
    (output : Before → Memory → ((Unit → Digest) × CommitMemory) → NativePublic.Ciphertext q dimension)
    (firstSmall : (2*(2^lanes)-1)*2+1 ≤ q) (roundSmall : (2*(2^lanes)-1)*3+1 ≤ q)
    (nodesEnough : 2*(2^lanes) ≤ (2*(2^lanes)-1)*2+1)
    (basis : Module.Basis (Fin (2^lanes)) (ZMod q) K) (dummy : Digest)
    (enough : ∀ before memory factor, ((base before memory).code factor).m ≤ Fintype.card (Fin (2^H ((base before memory).tag factor))))
    (capacity : ∀ before memory factor, 2^((base before memory).code factor).suffix ≤ ((base before memory).code factor).m*(2^lanes))
    (radius : Before → Memory → Unit → ℕ)
    (small : ∀ before memory factor, (radius before memory factor : ℚ≥0) <
      (Code.minDist (ReedSolomon.code (SymbolLift.liftedDomain (K := K) ((base before memory).domain factor)) ((base before memory).code factor).m :
        Set (Fin (2^H ((base before memory).tag factor)) → K)) : ℚ≥0)/3)
    (prior : ProbComp Before)
    (audited : ∀ before ∈ support prior, CheckpointExecution.Audited enc dummy (AmbientMatrixSource.Shape H) (state before)) :
    let native := fun before memory => KeySwitchPaddedExtraction.stage (base before memory) enc family positive
      (acc before memory) (output before memory) firstSmall roundSmall nodesEnough
    Pr{let outcome ← (prior >>= finish native get state dummy)}[
      ∃ result, outcome.2 = some result ∧
        PaddedPublicZeroCheck.OriginalRisk (native result.1.1 result.1.2) dummy (capacity result.1.1 result.1.2)
          (radius result.1.1 result.1.2) result.2 ∧
        ¬CheckpointCollision.Bad (AmbientMatrixSource.Shape H) (finalState native state outcome)] ≤
      ∑' before, Pr{let x ← prior}[x = before] *
        (select get before).elim 0 (fun item => rate (K := K) (base item.1) (radius item.1) item.2) := by
  classical
  dsimp only
  rw [prEvent_bind_eq_tsum]
  apply ENNReal.tsum_le_tsum
  intro before
  by_cases present : before ∈ support prior
  · apply mul_le_mul' le_rfl
    cases selected : select get before with
    | none =>
      simp only [finish, DependentStageContinuation.program, selected, Option.elim_none]
      apply (prEvent_eq_zero_of_forall_mem_support _ _ ?_).le
      intro actual supported event
      have same := eq_of_mem_support_pure (before,none) supported
      obtain ⟨_, someResult, _⟩ := event
      rw [show actual.2 = none from congrArg Prod.snd same] at someResult
      cases someResult
    | some item =>
      simp only [finish, DependentStageContinuation.program, selected, Option.elim_some, prEvent_norm]
      have localBound := KeySwitchPaddedExtraction.original_safe_bound (base item.1 item.2) enc family positive
        (acc item.1 item.2) (output item.1 item.2) firstSmall roundSmall nodesEnough basis dummy
        (enough item.1 item.2) (capacity item.1 item.2) (radius item.1 item.2)
        (small item.1 item.2) (state before) (audited before present)
      refine (prEvent_congr _ _ _ ?_).le.trans localBound
      intro result
      simp only [Option.some.injEq, exists_eq_left', finalState, DependentStageContinuation.finalState]
  · have zero : Pr{let x ← prior}[x = before] = 0 :=
      prEvent_eq_zero_of_forall_mem_support _ _ (fun x hx eq => present (eq ▸ hx))
    simp only [zero, zero_mul, le_refl]

end

/-- Uniform rate over the actual factory's memory-dependent code descriptors. -/
def bound : ENNReal := ⨆ memory, rate (K := K) base radius memory

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- A Goldilocks factory with the final-source layout meets the extraction
budget exactly when every private-memory branch supplies the required quota. -/
theorem goldilocks_uniform_quota {L : Type} [Field L] [DecidableEq L]
    [Algebra (ZMod NativeFields.goldilocksModulus) L]
    (factory : Memory → KeySwitchPaddedExtraction.Scheme
      (q := NativeFields.goldilocksModulus) (c := 8) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory)
      (CommitMemory := CommitMemory) (heights := H))
    (height : ∀ mem, H ((factory mem).tag ()) = 5)
    (width : ∀ mem, ((factory mem).code ()).m = 8) :
    bound (K := L) factory (fun _ _ => 8) ≤ ((2 : ENNReal)^128)⁻¹ ↔
      ∀ mem, 269 ≤ ((factory mem).code ()).queries := by
  have atLayout {h m n : ℕ} (d : Fin (2^h) ↪ ZMod NativeFields.goldilocksModulus)
      (hh : h = 5) (hm : m = 8) :
      arithmetic NativeFields.goldilocksModulus 8 2 +
        JointMatrixOpening.error (K := L) (m := m) (b := 4) (queries := n) d 8 ≤
        ((2 : ENNReal)^128)⁻¹ ↔ 269 ≤ n := by
    subst h m
    exact goldilocks_final_source_quota d n
  unfold bound
  rw [iSup_le_iff]
  apply forall_congr'
  intro mem
  simp only [rate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact atLayout ((factory mem).domain ()) (height mem) (width mem)

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- Uniformly charge the field tests once and retain only the memory-dependent
coefficient-opening error under the supremum. -/
theorem bound_le_arithmetic_add_opening :
    bound (K := K) base radius ≤ arithmetic q c lanes + ⨆ memory,
      JointMatrixOpening.error (K := K) (m := ((base memory).code ()).m) (b := 2^lanes)
        (queries := ((base memory).code ()).queries) ((base memory).domain ()) (radius memory ()) := by
  apply iSup_le
  intro memory
  simp only [rate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_le_add le_rfl (le_iSup (fun mem => JointMatrixOpening.error (K := K)
    (m := ((base mem).code ()).m) (b := 2^lanes) (queries := ((base mem).code ()).queries)
    ((base mem).domain ()) (radius mem ())) memory)

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- The native formula at every selected memory is bounded by the supremum. -/
theorem le_bound (memory : Memory) : rate (K := K) base radius memory ≤ bound (K := K) base radius :=
  le_iSup (fun memory => rate (K := K) base radius memory) memory

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- One final-source descriptor suffices to lower-bound the extraction term
in the native output bound, even when the other memory branches differ. -/
theorem final_source_uniform_floor
    (factory : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := c) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory)
      (CommitMemory := CommitMemory) (heights := H))
    (mem : Memory) (height : H ((factory mem).tag ()) = 5)
    (width : ((factory mem).code ()).m = 8)
    (small : 3 * radius mem () < PCSParameters.distance 5 8) :
    arithmetic q c 2 + ((23 : ENNReal)/32)^((factory mem).code ()).queries ≤
      bound (K := K) factory radius := by
  have atLayout {h m n r : ℕ} (dom : Fin (2^h) ↪ ZMod q)
      (hh : h = 5) (hm : m = 8) (hr : 3*r < PCSParameters.distance 5 8) :
      ((23 : ENNReal)/32)^n ≤
        JointMatrixOpening.error (K := K) (m := m) (b := 4) (queries := n) dom r := by
    subst h m
    exact final_source_opening_floor dom n r hr
  apply le_trans _ (le_bound (K := K) factory radius mem)
  simp only [rate, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact add_le_add le_rfl (atLayout ((factory mem).domain ()) height width small)

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- If the output analysis charges the entire uniform extraction rate against
work at scale 2^128, one 128-query final-source branch forces its work budget
above 2^67. This is a condition on that accounting inequality. -/
theorem final_source_work_budget_needed
    (factory : Memory → KeySwitchPaddedExtraction.Scheme (q := q) (c := c) (lanes := 2)
      (Input := Input) (Cfg := Cfg) (Response := Response) (Memory := Memory)
      (CommitMemory := CommitMemory) (heights := H))
    (mem : Memory) (height : H ((factory mem).tag ()) = 5)
    (width : ((factory mem).code ()).m = 8) (quota : ((factory mem).code ()).queries = 128)
    (small : 3 * radius mem () < PCSParameters.distance 5 8)
    (work : ENNReal) (accounted : (2 : ENNReal)^128 * bound (K := K) factory radius ≤ work) :
    (2 : ENNReal)^67 < work := by
  have floor := final_source_uniform_floor (K := K) radius factory mem height width small
  rw [quota] at floor
  have numerical : (2 : ENNReal)^67 < 2^128 * ((23 : ENNReal)/32)^128 := by
    apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
    norm_num [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow]
  exact numerical.trans_le ((mul_le_mul' le_rfl ((le_add_left le_rfl).trans floor)).trans accounted)

omit [DecidableEq Input] [DecidableEq Digest] [Fintype K] in
/-- Every available memory branch contributes at least the arithmetic term to the uniform bound. -/
theorem arithmetic_le_bound (memory : Memory) : arithmetic q c lanes ≤ bound (K := K) base radius :=
  (le_add_right le_rfl : arithmetic q c lanes ≤ rate (K := K) base radius memory).trans
    (le_bound (K := K) base radius memory)

end
end FormalProof4FHE.HasteBoots.ExtractionNativeRate

module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroVerifier
@[expose] public section

/-! Dimensions of the actual native packed operations. Zip and checked-access
semantics are retained; accepted preflight and actual successful operations
derive the count/width facts used by the initialized driver invariant. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions
open NativeGoldPackedZeroVerifier
open NativeGoldPackedZeroWire (Statement Proof First Row)
open NativeGoldPackedShape (Shape)
open NativeGoldCoefficientsQuery (Pair)
open NativeFieldRepresentation (GoldWord)
open NativeTranscript (Transcript)

theorem mapM_related {A B : Type} (items : List A) (f : A → Option B) (output : List B)
    (computed : items.mapM f = some output) : List.Forall₂ (fun item value => f item = some value) items output := by
  induction items generalizing output with
  | nil => have same := Option.some.inj computed; subst output; exact .nil
  | cons item rest ih =>
      cases head : f item with
      | none => simp [List.mapM_cons,head] at computed
      | some value =>
          cases tail : rest.mapM f with
          | none => simp [List.mapM_cons,head,tail] at computed
          | some values =>
              have same : value::values = output := by simpa [List.mapM_cons,head,tail] using computed
              subst output
              exact .cons head (ih values tail)

theorem related_right {A B : Type} {relation : A → B → Prop} {items : List A} {values : List B}
    (related : List.Forall₂ relation items values) (value : B) (member : value ∈ values) :
    ∃ item ∈ items, relation item value := by
  induction related with
  | nil => cases member
  | @cons item value' items values head tail ih =>
      rcases List.mem_cons.mp member with same | later
      · subst value; exact ⟨item,List.mem_cons_self,head⟩
      · obtain ⟨original,present,valid⟩ := ih later
        exact ⟨original,List.mem_cons_of_mem item present,valid⟩

structure Geometry (statement : Statement) (proof : Proof) where
  first : Shape
  head : statement.val.head? = some first
  positive : first.numVariables.val ≠ 0
  counts : statement.val.length = proof.val.length
  common : ∀ shape ∈ statement.val, shape.numVariables = first.numVariables ∧ shape.width = first.width

theorem zip_members {A B : Type} (entry : A × B) (items : List A) (others : List B)
    (member : entry ∈ items.zip others) : entry.1 ∈ items ∧ entry.2 ∈ others := by
  induction items generalizing others with
  | nil => simp at member
  | cons item items ih =>
      cases others with
      | nil => simp at member
      | cons other others =>
          rcases List.mem_cons.mp member with same | later
          · rw [same]; exact ⟨List.mem_cons_self,List.mem_cons_self⟩
          · have previous := ih others later
            exact ⟨List.mem_cons_of_mem item previous.1,List.mem_cons_of_mem other previous.2⟩

theorem preflight_geometry (transcript bound : Transcript) (statement : Statement) (proof : Proof)
    (infos : List NativeGoldPackedZeroPreflight.Info)
    (accepted : NativeGoldPackedZeroPreflight.beginVerify transcript statement proof = .ok (bound,infos)) :
    Nonempty (Geometry statement proof) := by
  have checked := NativeGoldPackedZeroPreflight.beginVerify_spec transcript bound statement proof infos accepted
  obtain ⟨first,head,collected⟩ := checked.2.1
  have related := NativeGoldPackedZeroPreflight.collect_spec first statement.val infos collected
  have counts := NativeGoldPackedZeroPreflight.checkInstances_spec statement.val infos proof.val checked.2.2
  have member : first ∈ statement.val := List.mem_of_head? head
  have leftRelated := related.flip
  obtain ⟨info,_,metadata⟩ := related_right leftRelated first member
  have positive := (NativeGoldPackedZeroPreflight.metadata_spec first info metadata.2.2).2.1
  refine ⟨⟨first,head,positive,counts.2.1,?_⟩⟩
  intro shape present
  obtain ⟨info,_,same⟩ := related_right leftRelated shape present
  exact ⟨same.1,same.2.1⟩

theorem equalityPoints_dimensions (width tailVars : ℕ) (values : List GoldWord)
    (count : values.length = width*tailVars) :
    (equalityPoints width tailVars values).length = width ∧
      ∀ point ∈ equalityPoints width tailVars values, point.length = tailVars := by
  by_cases empty : tailVars = 0
  · subst tailVars
    simp only [equalityPoints,ite_true,List.length_replicate]
    exact ⟨trivial,by intro point present; have same := List.eq_of_mem_replicate present; subst point; rfl⟩
  · simp only [equalityPoints,ite_eq_right empty,List.length_map,List.length_range]
    refine ⟨trivial,?_⟩
    intro point member
    obtain ⟨index,inside,same⟩ := List.mem_map.mp member
    subst point
    have bound := Nat.mul_le_mul_right tailVars (Nat.succ_le_of_lt (List.mem_range.mp inside))
    rw [Nat.succ_mul,←count] at bound
    simp only [List.length_take,List.length_drop]
    omega

theorem initial_dimensions (width : ℕ) (first : First) (mixing points output : List GoldWord)
    (computed : NativeGoldPackedFirstReduction.initial width first mixing points = some output) : output.length = width := by
  have related := mapM_related _ _ output computed
  simpa only [List.length_ofFn] using related.length_eq.symm

theorem initialBatch_dimensions (width : ℕ) (proof : Proof) (mixing points : List GoldWord) (output : List (List GoldWord))
    (computed : NativeGoldPackedFirstReduction.initialBatch width proof mixing points = some output) :
    output.length = proof.val.length ∧ ∀ row ∈ output, row.length = width := by
  have related := NativeGoldPackedFirstReduction.initialBatch_related width proof mixing points output computed
  refine ⟨related.length_eq.symm,?_⟩
  intro row present
  obtain ⟨certificate,_,actual⟩ := related_right related row present
  exact initial_dimensions width certificate.first mixing points row actual

theorem evaluate_dimensions (message : Row) (challenges output : List GoldWord)
    (computed : NativeGoldPackedBatchUpdate.evaluate message challenges = some output) : output.length = challenges.length :=
  (mapM_related challenges _ output computed).length_eq.symm

theorem update_dimensions (width : ℕ) (expected : List (List GoldWord)) (messages : List Row)
    (challenges : List GoldWord) (output : List (List GoldWord))
    (widths : ∀ row ∈ expected, row.length = width) (count : challenges.length = width)
    (computed : NativeGoldPackedBatchUpdate.update expected messages challenges = some output) :
    output.length = expected.length ∧ ∀ row ∈ output, row.length = width := by
  refine ⟨NativeGoldPackedBatchUpdate.update_length expected messages challenges output computed,?_⟩
  induction expected generalizing messages output with
  | nil => have same := Option.some.inj computed; subst output; simp only [List.not_mem_nil,false_implies,implies_true]
  | cons prior expected ih =>
      cases messages with
      | nil => have same := Option.some.inj computed; subst output; exact widths
      | cons message messages =>
          obtain ⟨values,actual,mapped⟩ := Option.bind_eq_some_iff.mp computed
          obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
          cases same
          intro row present
          rcases List.mem_cons.mp present with same | later
          · subst row; exact (evaluate_dimensions message challenges values actual).trans count
          · exact ih messages rest (fun row present => widths row (List.mem_cons_of_mem prior present)) read row later

theorem claims_related (statement : Statement) (machine : Machine) (first : Pair) (output : List Subclaim)
    (computed : claims statement machine first = some output) :
    List.Forall₂ (fun entry claim => claim.query = first::machine.state.tail ∧ claim.expected = entry.2 ∧
      NativeGoldPackedPublicEquality.evaluate entry.1.1.width.val entry.1.2 machine.state.mixing machine.state.tail = some claim.equality)
      ((statement.val.zip machine.state.equalities).zip machine.state.expected) output := by
  have actual := mapM_related _ _ output computed
  apply actual.imp
  intro entry claim read
  obtain ⟨equality,computed,same⟩ := Option.map_eq_some_iff.mp read
  cases same
  exact ⟨rfl,rfl,computed⟩

theorem claims_length (statement : Statement) (machine : Machine) (first : Pair) (output : List Subclaim)
    (equalities : machine.state.equalities.length = statement.val.length)
    (expected : machine.state.expected.length = statement.val.length)
    (computed : claims statement machine first = some output) : output.length = statement.val.length := by
  have count := (claims_related statement machine first output computed).length_eq.symm
  simpa only [List.length_zip,equalities,expected,Nat.min_self] using count

theorem checked_matrix_valid (width : ℕ) (values : List GoldWord) (matrix : NativeGoldMatrix.Matrix)
    (computed : NativeGoldMatrix.checked width values = some matrix) : NativeGoldMatrix.validate matrix width = true := by
  unfold NativeGoldMatrix.checked at computed
  split at computed
  · rename_i valid
    cases Option.some.inj computed
    exact valid
  · contradiction

theorem challenge_valid (challenges : List GoldWord) (pair : Pair)
    (computed : NativeGoldPackedChallengePair.challengePair challenges = some pair) :
    NativeGoldMatrix.validate pair.zero challenges.length = true ∧ NativeGoldMatrix.validate pair.one challenges.length = true := by
  unfold NativeGoldPackedChallengePair.challengePair at computed
  dsimp only at computed
  split at computed
  · contradiction
  · obtain ⟨blocks,_,built⟩ := Option.bind_eq_some_iff.mp computed
    unfold NativeGoldPackedChallengePair.build at built
    obtain ⟨zero,zeroRead,mapped⟩ := Option.bind_eq_some_iff.mp built
    obtain ⟨one,oneRead,same⟩ := Option.map_eq_some_iff.mp mapped
    cases same
    exact ⟨checked_matrix_valid _ _ _ zeroRead,checked_matrix_valid _ _ _ oneRead⟩

theorem packet_related (proof : Proof) (packet : NativeGoldPackedZeroWire.RoundPacket)
    (computed : NativeGoldPackedBatchRoundPacket.packet packet.round proof = some packet) :
    List.Forall₂ (fun certificate message => certificate.rest.val[packet.round.val]? = some message)
      proof.val packet.messages.val := by
  unfold NativeGoldPackedBatchRoundPacket.packet at computed
  obtain ⟨messages,collected,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · have same : messages = packet.messages.val :=
      congrArg (fun result : NativeGoldPackedZeroWire.RoundPacket => result.messages.val) (Option.some.inj rest)
    rw [←same]
    exact NativeGoldPackedBatchRoundPacket.collect_related _ _ _ collected
  · contradiction

theorem checked_related (width : ℕ) (messages : List Row) (expected : List (List GoldWord))
    (count : messages.length = expected.length) (checked : check width messages expected = true) :
    List.Forall₂ (fun message prior => ∃ fits : prior.length < 2^64,
      NativeGoldPackedChecks.checkRound width message ⟨prior,fits⟩ = true) messages expected := by
  simp only [check,List.all_eq_true] at checked
  apply List.forall₂_iff_zip.mpr
  refine ⟨count,?_⟩
  intro message prior member
  have individual := checked (message,prior) member
  split at individual
  · rename_i fits
    exact ⟨fits,individual⟩
  · cases individual

end FormalProof4FHE.HasteBoots.NativeGoldPackedZeroDimensions

module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationSampling
@[expose] public section

/-! The canonical Brakedown linear verifier's raw trusted relations, proof,
source-context frame and ordered lane checks. Coefficient normalization,
value validation and claim normalization are the native Brakedown identities.
The proof contains evaluations/openings, never private source tables. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearWire
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Codec Vector product vector transport usize)
open NativeFieldRepresentation (GoldWord goldCanonical)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Table Row)
open NativeGoldPcsOpening (Opening)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

abbrev Relation := NativePrefixCodec.Vector (GoldWord × Usize)
abbrev Relations := NativePrefixCodec.Vector Relation
def relationCodec : Codec Relation := vector (product usize usize)
def relationsCodec : Codec Relations := vector relationCodec
structure Proof where
  values : Table
  openings : Vector Opening
def proofEquiv : (Table × Vector Opening) ≃ Proof where
  toFun := fun x => ⟨x.1,x.2⟩
  invFun := fun x => (x.values,x.openings)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def proofCodec : Codec Proof := transport (product NativeLookupRequestWire.tableCodec (vector NativeGoldPcsOpening.codec)) proofEquiv

def valid (sources : Vector (Oracle Stored)) (relations : Relations) (first : Oracle Stored) : Bool :=
  !relations.val.isEmpty && relations.val.all (fun relation => !relation.val.isEmpty &&
    relation.val.all (fun term => decide (term.2.val < sources.val.length))) &&
    sources.val.all (fun source => decide (source.parameters.width = first.parameters.width ∧
      source.parameters.numVariables = first.parameters.numVariables)) &&
    decide (2*first.parameters.width.val < NativeFields.goldilocksModulus)

def payload (keys : Vector NativeCanonicalLookupWire.Source) (relations : Relations) : Input :=
  (vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys ++ relationsCodec.encode relations
def append (parent : Transcript) (keys : Vector NativeCanonicalLookupWire.Source) (relations : Relations) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical linear relations v1") (payload keys relations)

structure Bound where
  first : Oracle Stored
  keys : Vector NativeCanonicalLookupWire.Source
  parent : Transcript
def binding (parent : Transcript) (sources : Vector (Oracle Stored)) (relations : Relations) : Program (Option Bound) :=
  match sources.val.head? with
  | none => .pure none
  | some first => if valid sources relations first then
      bind (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) (fun keys => match keys with
        | none => .pure none
        | some keys => if fits : keys.length < 2^64 then
            .pure (some ⟨first,⟨keys,fits⟩,append parent ⟨keys,fits⟩ relations⟩)
          else .pure none)
    else .pure none

def residual (values : Table) (lane : ℕ) : List (GoldWord × Usize) → GoldWord → Option GoldWord
  | [],out => some out
  | (coefficient,index)::rest,out => (values.val[index.val]?).bind (fun row =>
      (row.val[lane]?).bind (fun value => residual values lane rest (NativeGoldArithmetic.add out (NativeGoldArithmetic.mul coefficient value))))
def check (width : Usize) (relations : Relations) (proof : Proof) : Bool :=
  proof.values.val.all (fun row => decide (row.val.length = width.val)) &&
    relations.val.all (fun relation => (List.range width.val).all (fun lane =>
      match residual proof.values lane relation.val 0 with
      | none => false
      | some value => decide (goldCanonical value = 0)))
def counts (sources : Vector (Oracle Stored)) (proof : Proof) : Bool :=
  decide (proof.openings.val.length = sources.val.length ∧ proof.values.val.length = sources.val.length)

theorem proof_prefix (proof : Proof) (suffix : Input) :
    proofCodec.read (proofCodec.encode proof ++ suffix) = some (proof,suffix) := proofCodec.read_encode _ _
theorem relations_prefix (relations : Relations) (suffix : Input) :
    relationsCodec.read (relationsCodec.encode relations ++ suffix) = some (relations,suffix) := relationsCodec.read_encode _ _
theorem binding_origin (parent : Transcript) (sources : Vector (Oracle Stored)) (relations : Relations) (world : World) (out : Bound)
    (computed : (run (binding parent sources relations) world).run.1 = some out) :
    sources.val.head? = some out.first ∧ valid sources relations out.first = true ∧
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) world).run.1 = some out.keys.val ∧
      out.parent = append parent out.keys relations := by
  unfold binding at computed
  cases firstAt : sources.val.head? with
  | none => simp only [firstAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some first =>
      simp only [firstAt] at computed
      split at computed
      · rename_i checked
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
        cases keysAt : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row sources.val) world).run.1 with
        | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
        | some keys =>
            simp only [keysAt] at computed
            split at computed
            · cases Option.some.inj computed
              exact ⟨rfl,checked,rfl,rfl⟩
            · cases computed
      · cases computed

theorem check_spec (width : Usize) (relations : Relations) (proof : Proof) (checked : check width relations proof = true) :
    (∀ row ∈ proof.values.val, row.val.length = width.val) ∧
      ∀ relation ∈ relations.val, ∀ lane < width.val, ∃ value,
        residual proof.values lane relation.val 0 = some value ∧ goldCanonical value = 0 := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range] at checked
  refine ⟨checked.1,?_⟩
  intro relation member lane bound
  have zero := checked.2 relation member lane bound
  cases result : residual proof.values lane relation.val 0 with
  | none => simp only [result] at zero; contradiction
  | some value => exact ⟨value,rfl,by simpa only [result,decide_eq_true_eq] using zero⟩

theorem counts_spec (sources : Vector (Oracle Stored)) (proof : Proof) (checked : counts sources proof = true) :
    proof.openings.val.length = sources.val.length ∧ proof.values.val.length = sources.val.length := of_decide_eq_true checked

theorem residual_value (values : Table) (lane : ℕ) (terms : List (GoldWord × Usize)) (out result : GoldWord)
    (computed : residual values lane terms out = some result) :
    ∃ words, List.Forall₂ (fun term word => ∃ row, values.val[term.2.val]? = some row ∧ row.val[lane]? = some word) terms words ∧
      NativeFieldRepresentation.goldValue result = NativeFieldRepresentation.goldValue out+
        ((terms.zip words).map (fun term => NativeFieldRepresentation.goldValue term.1.1*NativeFieldRepresentation.goldValue term.2)).sum := by
  induction terms generalizing out with
  | nil =>
      cases Option.some.inj computed
      exact ⟨[],.nil,by simp⟩
  | cons term rest ih =>
      rcases term with ⟨coefficient,index⟩
      obtain ⟨row,rowAt,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨word,wordAt,later⟩ := Option.bind_eq_some_iff.mp later
      obtain ⟨words,reads,meaning⟩ := ih _ later
      refine ⟨word::words,.cons ⟨row,rowAt,wordAt⟩ reads,?_⟩
      simpa only [List.zip_cons_cons,List.map_cons,List.sum_cons,NativeGoldArithmetic.add_value,
        NativeGoldArithmetic.mul_value,add_assoc] using meaning

theorem check_field (width : Usize) (relations : Relations) (proof : Proof) (checked : check width relations proof = true) :
    ∀ relation ∈ relations.val, ∀ lane < width.val, ∃ words,
      List.Forall₂ (fun term word => ∃ row, proof.values.val[term.2.val]? = some row ∧ row.val[lane]? = some word) relation.val words ∧
      ((relation.val.zip words).map (fun term => NativeFieldRepresentation.goldValue term.1.1*NativeFieldRepresentation.goldValue term.2)).sum = 0 := by
  intro relation member lane bound
  obtain ⟨value,computed,zero⟩ := (check_spec width relations proof checked).2 relation member lane bound
  obtain ⟨words,reads,meaning⟩ := residual_value proof.values lane relation.val 0 value computed
  have valueZero : NativeFieldRepresentation.goldValue value = 0 := by
    rw [← NativeFieldRepresentation.goldCanonical_cast,zero]
    rfl
  refine ⟨words,reads,?_⟩
  have sumEq : ((relation.val.zip words).map (fun term => NativeFieldRepresentation.goldValue term.1.1*NativeFieldRepresentation.goldValue term.2)).sum =
      NativeFieldRepresentation.goldValue value := by
    simpa only [NativeFieldRepresentation.goldValue,Fin.val_zero,Nat.cast_zero,zero_add] using meaning.symm
  exact sumEq.trans valueZero

end FormalProof4FHE.HasteBoots.NativeGoldLinearWire

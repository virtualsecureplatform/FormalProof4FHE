module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearMessage
public import FormalProof4FHE.HasteBoots.VectorWireEncodeCost
@[expose] public section

/-! Measured complete raw linear-relation vector codecs. Every coefficient
and index is read and encoded, including zero terms and repeated addresses.
Untrusted counts stop on consumed input rather than an assumed count cap. -/
namespace FormalProof4FHE.HasteBoots.StoredLinearRelationsCost
open InputIndexedOracle (Input)
open SolverOperationCost (Run)
open NativePrefixCodec (Vector Codec product vector usize)
abbrev Term := NativeFieldRepresentation.GoldWord × NativeUsizeMessage.Usize
abbrev Relation := NativePrefixCodec.Vector Term
abbrev Relations := NativePrefixCodec.Vector Relation

def termCodec : Codec Term := product usize usize

def readTerm (input : Input) : Run (Option (Term × Input)) :=
  let coefficient := IntegerPrefixCost.readUsize input
  match coefficient.value with
  | none => ⟨none,coefficient.cost+3⟩
  | some (value,tail) =>
    let index := IntegerPrefixCost.readUsize tail
    ⟨index.value.map (fun result => ((value,result.1),result.2)),coefficient.cost+index.cost+5⟩

theorem readTerm_value (input : Input) : (readTerm input).value = termCodec.read input := by
  simp only [readTerm,termCodec,product,usize]
  cases first : (IntegerPrefixCost.readUsize input).value <;> rfl

theorem readTerm_size (input : Input) (term : Term) (rest : Input)
    (found : (readTerm input).value = some (term,rest)) : rest.length+2 ≤ input.length := by
  simp only [readTerm] at found
  split at found
  · contradiction
  · rename_i coefficient tail first
    obtain ⟨pair,second,same⟩ := Option.map_eq_some_iff.mp found
    have left := (IntegerPrefixCost.readUsize_remaining input coefficient tail first).1
    have right := (IntegerPrefixCost.readUsize_remaining tail pair.1 pair.2 second).1
    cases same
    omega

theorem readTerm_cost (input : Input) : (readTerm input).cost ≤ 207 := by
  have first := IntegerPrefixCost.readUsize_cost input
  simp only [readTerm]
  split
  · dsimp only; omega
  · rename_i coefficient tail found
    have second := IntegerPrefixCost.readUsize_cost tail
    dsimp only
    omega

private theorem term_bounded (input : Input) : (readTerm input).cost ≤ 210*(input.length+1) := by
  have cost := readTerm_cost input
  omega
private theorem term_success (input : Input) (term : Term) (rest : Input)
    (found : (readTerm input).value = some (term,rest)) : (readTerm input).cost ≤ 210*(input.length-rest.length)+1 := by
  have cost := readTerm_cost input
  have size := readTerm_size input term rest found
  omega
private theorem term_progress (input : Input) (term : Term) (rest : Input)
    (found : (readTerm input).value = some (term,rest)) : rest.length < input.length := by
  have size := readTerm_size input term rest found
  omega

def relationWeight (relation : Relation) := VectorWireReadCost.weight (fun _ : Term => 1) relation.val

def readRelation (input : Input) : Run (Option (Relation × Input)) := VectorWireReadCost.read readTerm input

theorem readRelation_value (input : Input) : (readRelation input).value = (vector termCodec).read input :=
  VectorWireReadCost.read_value readTerm termCodec readTerm_value input

theorem readRelation_size (input : Input) (relation : Relation) (rest : Input)
    (found : (readRelation input).value = some (relation,rest)) : relationWeight relation+rest.length+1 ≤ input.length :=
  VectorWireReadCost.read_size readTerm (fun _ => 1) (fun bytes term rest found => by
    have size := readTerm_size bytes term rest found; omega) input relation rest found

theorem readRelation_cost (input : Input) : (readRelation input).cost ≤ 216*(input.length+1)+3 :=
  VectorWireReadCost.read_cost readTerm 210 (by decide) term_bounded term_success term_progress input

theorem readRelation_success (input : Input) (relation : Relation) (rest : Input)
    (found : (readRelation input).value = some (relation,rest)) : (readRelation input).cost ≤ 216*(input.length-rest.length)+1 :=
  VectorWireReadCost.read_success_cost readTerm 210 (by decide) term_success term_progress input relation rest found

private theorem relation_bounded (input : Input) : (readRelation input).cost ≤ 219*(input.length+1) := by
  have cost := readRelation_cost input; omega
private theorem relation_success (input : Input) (relation : Relation) (rest : Input)
    (found : (readRelation input).value = some (relation,rest)) : (readRelation input).cost ≤ 219*(input.length-rest.length)+1 := by
  have cost := readRelation_success input relation rest found
  omega
private theorem relation_progress (input : Input) (relation : Relation) (rest : Input)
    (found : (readRelation input).value = some (relation,rest)) : rest.length < input.length := by
  have size := readRelation_size input relation rest found; omega

def weight (relations : Relations) := VectorWireReadCost.weight relationWeight relations.val

def read (input : Input) : Run (Option (Relations × Input)) := VectorWireReadCost.read readRelation input

theorem read_value (input : Input) : (read input).value = (vector (vector termCodec)).read input :=
  VectorWireReadCost.read_value readRelation (vector termCodec) readRelation_value input

theorem read_size (input : Input) (relations : Relations) (rest : Input)
    (found : (read input).value = some (relations,rest)) : weight relations+rest.length+1 ≤ input.length :=
  VectorWireReadCost.read_size readRelation relationWeight readRelation_size input relations rest found

theorem read_cost (input : Input) : (read input).cost ≤ 225*(input.length+1)+3 :=
  VectorWireReadCost.read_cost readRelation 219 (by decide) relation_bounded relation_success relation_progress input

def encodeTerm (term : Term) : Run Input :=
  let coefficient := IntegerEncodingCost.encode term.1
  let index := IntegerEncodingCost.encode term.2
  let joined := RowEncodingCost.append coefficient.value index.value
  ⟨joined.value,coefficient.cost+index.cost+joined.cost+4⟩

theorem encodeTerm_value (term : Term) : (encodeTerm term).value = termCodec.encode term := by
  simp only [encodeTerm,RowEncodingCost.append_value,IntegerEncodingCost.encode_value,termCodec,product,usize]

theorem encodeTerm_size (term : Term) : (encodeTerm term).value.length ≤ 18 := by
  have left := IntegerEncodingCost.encode_length term.1
  have right := IntegerEncodingCost.encode_length term.2
  simp only [encodeTerm,RowEncodingCost.append_value,List.length_append]
  omega

theorem encodeTerm_cost (term : Term) : (encodeTerm term).cost ≤ 150 := by
  have left := IntegerEncodingCost.encode_cost term.1
  have right := IntegerEncodingCost.encode_cost term.2
  have size := IntegerEncodingCost.encode_length term.1
  simp only [encodeTerm,RowEncodingCost.append_cost]
  omega

def encodeRelation (relation : Relation) : Run Input := VectorWireEncodeCost.encode encodeTerm relation

theorem encodeRelation_value (relation : Relation) : (encodeRelation relation).value = (vector termCodec).encode relation :=
  VectorWireEncodeCost.encode_value encodeTerm termCodec encodeTerm_value relation

theorem encodeRelation_size (relation : Relation) : (encodeRelation relation).value.length ≤ 9*(relationWeight relation+1) :=
  VectorWireEncodeCost.encode_size encodeTerm (fun _ => 1) (fun term => encodeTerm_size term) relation

theorem encodeRelation_cost (relation : Relation) : (encodeRelation relation).cost ≤ 136*relationWeight relation+93 :=
  VectorWireEncodeCost.encode_cost encodeTerm (fun _ => 1) 100 (fun term => by have cost := encodeTerm_cost term; omega)
    (fun term => encodeTerm_size term) relation

def encode (relations : Relations) : Run Input := VectorWireEncodeCost.encode encodeRelation relations

theorem encode_value (relations : Relations) : (encode relations).value = (vector (vector termCodec)).encode relations :=
  VectorWireEncodeCost.encode_value encodeRelation (vector termCodec) encodeRelation_value relations

theorem encode_size (relations : Relations) : (encode relations).value.length ≤ 9*(weight relations+1) :=
  VectorWireEncodeCost.encode_size encodeRelation relationWeight encodeRelation_size relations

theorem encode_cost (relations : Relations) : (encode relations).cost ≤ 172*weight relations+93 :=
  VectorWireEncodeCost.encode_cost encodeRelation relationWeight 136
    (fun relation => by have cost := encodeRelation_cost relation; omega) encodeRelation_size relations

end FormalProof4FHE.HasteBoots.StoredLinearRelationsCost

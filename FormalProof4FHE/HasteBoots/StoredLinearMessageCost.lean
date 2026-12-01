module
public import FormalProof4FHE.HasteBoots.StoredLinearRelationsCost
public import FormalProof4FHE.HasteBoots.StoredSourceVectorCost
public import FormalProof4FHE.HasteBoots.NativeExactCodec
@[expose] public section

/-! Complete measured linear-message decoding. Raw ordered sources and relation
terms are retained; EOF and canonical re-encoding are checked and charged. -/
namespace FormalProof4FHE.HasteBoots.StoredLinearMessageCost
open InputIndexedOracle (Input)
open SolverOperationCost (Run)
structure Stored where
  sources : StoredSourceVectorReadCost.Sources
  relations : StoredLinearRelationsCost.Relations

def view (data : Stored) : NativeGoldLinearMessage.Data :=
  (StoredSourceVectorReadCost.view data.sources,data.relations)

def read (input : Input) : Run (Option (Stored × Input)) :=
  let sources := StoredSourceVectorReadCost.read input
  match sources.value with
  | none => ⟨none,sources.cost+3⟩
  | some (roots,tail) =>
    let relations := StoredLinearRelationsCost.read tail
    ⟨relations.value.map (fun pair => (⟨roots,pair.1⟩,pair.2)),sources.cost+relations.cost+5⟩

theorem read_value (input : Input) :
    (read input).value.map (fun pair => (view pair.1,pair.2)) = NativeGoldLinearMessage.codec.read input := by
  change _ = (NativeCanonicalLookupWire.sourcesCodec.read input).bind (fun left =>
    ((NativePrefixCodec.vector (NativePrefixCodec.vector StoredLinearRelationsCost.termCodec)).read left.2).map
      (fun right => ((left.1,right.1),right.2)))
  simp only [←StoredSourceVectorReadCost.read_value,←StoredLinearRelationsCost.read_value]
  cases sources : (StoredSourceVectorReadCost.read input).value with
  | none => simp only [read,sources,Option.map_none,Option.bind_none]
  | some pair =>
    rcases pair with ⟨roots,tail⟩
    simp only [read,sources,Option.map_some,Option.bind_some]
    cases relations : (StoredLinearRelationsCost.read tail).value <;> rfl

theorem read_size (input : Input) (data : Stored) (rest : Input)
    (found : (read input).value = some (data,rest)) :
    128*data.sources.val.length+StoredLinearRelationsCost.weight data.relations+rest.length+2 ≤ input.length := by
  simp only [read] at found
  split at found
  · contradiction
  · rename_i roots tail first
    obtain ⟨pair,second,same⟩ := Option.map_eq_some_iff.mp found
    have left := StoredSourceVectorReadCost.read_size input roots tail first
    have right := StoredLinearRelationsCost.read_size tail pair.1 pair.2 second
    cases same
    dsimp only
    omega

theorem read_cost (input : Input) : (read input).cost ≤ 1145*input.length+1300 := by
  have sources := StoredSourceVectorReadCost.read_cost input
  have divided := Nat.div_le_self input.length 128
  simp only [read]
  split
  · dsimp only; omega
  · rename_i roots tail found
    have size := StoredSourceVectorReadCost.read_size input roots tail found
    have relations := StoredLinearRelationsCost.read_cost tail
    dsimp only
    omega

def encode (data : Stored) : Run Input :=
  let sources := StoredSourceVectorCost.encode data.sources
  let relations := StoredLinearRelationsCost.encode data.relations
  let joined := RowEncodingCost.append sources.value relations.value
  ⟨joined.value,sources.cost+relations.cost+joined.cost+4⟩

theorem encode_value (data : Stored) :
    (encode data).value = NativeGoldLinearMessage.codec.encode (view data) := by
  simp only [encode,RowEncodingCost.append_value,StoredSourceVectorCost.encode_value,
    StoredLinearRelationsCost.encode_value,NativeGoldLinearMessage.codec,NativePrefixCodec.product,
    view,StoredLinearRelationsCost.termCodec]

theorem encode_cost (data : Stored) : (encode data).cost ≤
    1232*data.sources.val.length+172*StoredLinearRelationsCost.weight data.relations+218 := by
  have sources := StoredSourceVectorCost.encode_cost data.sources
  have relations := StoredLinearRelationsCost.encode_cost data.relations
  have bodySize (roots : List StoredSourceVectorReadCost.Source) :
      (StoredSourceVectorCost.body roots).value.length = 128*roots.length := by
    induction roots with
    | nil => rfl
    | cons head tail ih =>
      simp only [StoredSourceVectorCost.body,RowEncodingCost.append_value,List.length_append,
        StoredSourceVectorCost.sourceBytes_size,ih,List.length_cons]
      omega
  have prefixSize := IntegerEncodingCost.encode_length
    (⟨(RowEncodingCost.length data.sources.val).value,by
      rw [RowEncodingCost.length_value]; exact data.sources.property⟩ : NativeUsizeMessage.Usize)
  have sourceSize : (StoredSourceVectorCost.encode data.sources).value.length ≤
      128*data.sources.val.length+9 := by
    simp only [StoredSourceVectorCost.encode,RowEncodingCost.append_value,List.length_append,bodySize]
    omega
  simp only [encode,RowEncodingCost.append_cost]
  omega

def parse (input : Input) : Run (Option Stored) :=
  let result := read input
  match result.value with
  | none => ⟨none,result.cost+2⟩
  | some (data,rest) => ⟨if rest = [] then some data else none,result.cost+3⟩

theorem parse_cost (input : Input) : (parse input).cost ≤ 1145*input.length+1303 := by
  have cost := read_cost input
  simp only [parse]
  split <;> dsimp only <;> omega

theorem parse_size (input : Input) (data : Stored) (found : (parse input).value = some data) :
    128*data.sources.val.length+StoredLinearRelationsCost.weight data.relations ≤ input.length := by
  simp only [parse] at found
  split at found
  · contradiction
  · rename_i value rest parsed
    have size := read_size input value rest parsed
    split at found
    · cases Option.some.inj found; omega
    · contradiction

def decode (input : Input) : Run (Option Stored) :=
  let parsed := parse input
  match parsed.value with
  | none => ⟨none,parsed.cost+2⟩
  | some data =>
    let canonical := encode data
    let compared := BytePrefixMatchCost.equal canonical.value input
    ⟨if compared.value then some data else none,parsed.cost+canonical.cost+compared.cost+5⟩

theorem decode_value (input : Input) :
    (decode input).value.map view = NativeExactCodec.read NativeGoldLinearMessage.codec input := by
  simp only [NativeExactCodec.read,←read_value]
  cases parsed : (read input).value with
  | none => simp only [decode,parse,parsed,Option.map_none,Option.bind_none]
  | some pair =>
    rcases pair with ⟨data,rest⟩
    by_cases ended : rest = [] <;>
      by_cases same : NativeGoldLinearMessage.codec.encode (view data) = input <;>
      simp [decode,parse,parsed,ended,same,encode_value,BytePrefixMatchCost.equal_value]

theorem decode_cost (input : Input) : (decode input).cost ≤ 1400*input.length+2000 := by
  have parsed := parse_cost input
  simp only [decode]
  split
  · dsimp only; omega
  · rename_i data found
    have size := parse_size input data found
    have encoded := encode_cost data
    have compared := BytePrefixMatchCost.equal_cost (encode data).value input
    have matched := Nat.min_le_right (encode data).value.length input.length
    dsimp only
    omega
end FormalProof4FHE.HasteBoots.StoredLinearMessageCost

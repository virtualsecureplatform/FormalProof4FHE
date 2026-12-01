module

public import FormalProof4FHE.HasteBoots.MerkleOracle

@[expose] public section

/-!
# Payload recovery from the frozen hash transcript

The resolver scans only the supplied prefix log. A matching response whose
input decodes as a leaf supplies its entire column payload. Collision-freedom
of that prefix makes the recovered payload unique. These deterministic facts
do not assert a bound on hash collisions or on later target hits.
-/

namespace FormalProof4FHE.HasteBoots.MerklePayload

noncomputable section

variable {Input Digest Payload : Type} [DecidableEq Digest]

/-- Payload candidates in prefix-log order, retaining repeated inputs. -/
def candidates (enc : MerkleOracle.Encoding Input Digest Payload)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest) : List Payload :=
  log.filterMap (fun entry => if entry.2 = label then
    (MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ())
      (enc.leaf_injective ())).decode entry.1 else none)

/-- One fixed payload resolver for the entire committed word. -/
def resolve (enc : MerkleOracle.Encoding Input Digest Payload)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest) : Option Payload :=
  (candidates enc log label).head?

omit [DecidableEq Digest] in
/-- Agreement of the two leaf encodings at one input gives agreement
of their partial inverse decoders at that input. -/
theorem decode_map_of_leaf_iff {Other : Type}
    (enc : MerkleOracle.Encoding Input Digest Payload) (other : MerkleOracle.Encoding Input Digest Other)
    (values : Payload → Other) (input : Input)
    (sameLeaf : ∀ value, other.leaf () value = input ↔
      ∃ payload, enc.leaf () payload = input ∧ values payload = value) :
    (MerkleTreeHashing.RoleDecoder.ofInjective (other.leaf ()) (other.leaf_injective ())).decode input =
      ((MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ()) (enc.leaf_injective ())).decode input).map values := by
  let first := MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ()) (enc.leaf_injective ())
  let second := MerkleTreeHashing.RoleDecoder.ofInjective (other.leaf ()) (other.leaf_injective ())
  change second.decode input = (first.decode input).map values
  cases recovered : first.decode input with
  | some payload =>
    have encoded := first.encode_decode input payload recovered
    have otherEncoded := (sameLeaf (values payload)).2 ⟨payload, encoded, rfl⟩
    rw [← otherEncoded]
    exact second.decode_encode (values payload)
  | none =>
    cases alternative : second.decode input with
    | none => rfl
    | some value =>
      obtain ⟨payload, encoded, _⟩ := (sameLeaf value).1 (second.encode_decode input value alternative)
      have present : first.decode input = some payload := by
        rw [← encoded]
        exact first.decode_encode payload
      rw [recovered] at present
      cases present

/-- Interpreting leaf payloads through a value map preserves the first
candidate selected from a shared prefix, if the two leaf decoders agree
on the inputs in that prefix. -/
theorem resolve_map {Other : Type} (enc : MerkleOracle.Encoding Input Digest Payload)
    (other : MerkleOracle.Encoding Input Digest Other) (values : Payload → Other)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest)
    (aligned : ∀ entry ∈ log,
      (MerkleTreeHashing.RoleDecoder.ofInjective (other.leaf ()) (other.leaf_injective ())).decode entry.1 =
        ((MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ()) (enc.leaf_injective ())).decode entry.1).map values) :
    resolve other log label = (resolve enc log label).map values := by
  have mapped : candidates other log label = (candidates enc log label).map values := by
    induction log with
    | nil => rfl
    | cons entry rest ih =>
      have head := aligned entry List.mem_cons_self
      have tail := ih (fun next member => aligned next (List.mem_cons_of_mem _ member))
      simp only [candidates, List.filterMap_cons] at tail ⊢
      split_ifs
      · rw [head, tail]
        cases (MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ())
          (enc.leaf_injective ())).decode entry.1 <;> rfl
      · exact tail
  simp only [resolve, mapped, List.head?_map]

/-- Candidate membership is exactly the corresponding complete leaf query in the log. -/
theorem mem_candidates_iff (enc : MerkleOracle.Encoding Input Digest Payload)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest) (payload : Payload) :
    payload ∈ candidates enc log label ↔
      (⟨enc.leaf () payload, label⟩ : (_input : Input) × Digest) ∈ log := by
  classical
  simp only [candidates, List.mem_filterMap]
  constructor
  · rintro ⟨⟨input, output⟩, member, decoded⟩
    split_ifs at decoded with equal
    dsimp only at equal decoded
    subst output
    have original := (MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ())
      (enc.leaf_injective ())).encode_decode input payload decoded
    simpa only [← original] using member
  · intro member
    refine ⟨⟨enc.leaf () payload, label⟩, member, ?_⟩
    simp only [ite_true, (MerkleTreeHashing.RoleDecoder.ofInjective (enc.leaf ())
      (enc.leaf_injective ())).decode_encode]

/-- Every resolved payload has a supporting query in the same frozen prefix. -/
theorem resolve_spec (enc : MerkleOracle.Encoding Input Digest Payload)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest) (payload : Payload)
    (resolved : resolve enc log label = some payload) :
    (⟨enc.leaf () payload, label⟩ : (_input : Input) × Digest) ∈ log := by
  apply (mem_candidates_iff enc log label payload).mp
  exact List.mem_of_mem_head? resolved

/-- In a collision-free prefix, an available leaf payload is recovered exactly,
independently of other query roles, log repetitions, or earlier candidates. -/
theorem resolve_of_mem (enc : MerkleOracle.Encoding Input Digest Payload)
    (log : MerkleTreeExtractor.QueryLog Input Digest) (label : Digest) (payload : Payload)
    (injective : MerkleTreeExtractor.ResponseInjectiveOn log)
    (member : (⟨enc.leaf () payload, label⟩ : (_input : Input) × Digest) ∈ log) :
    resolve enc log label = some payload := by
  have available := (mem_candidates_iff enc log label payload).mpr member
  have unique : ∀ other ∈ candidates enc log label, other = payload := by
    intro other candidate
    have same := injective _ ((mem_candidates_iff enc log label other).mp candidate) _ member rfl
    exact enc.leaf_injective () same
  cases values : candidates enc log label with
  | nil => simp only [values, List.not_mem_nil] at available
  | cons head tail =>
    have same : head = payload := unique head (by simp only [values, List.mem_cons, true_or])
    simp only [resolve, values, List.head?_cons, same]

end

end FormalProof4FHE.HasteBoots.MerklePayload

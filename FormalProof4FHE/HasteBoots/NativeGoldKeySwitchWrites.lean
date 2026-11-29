module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
@[expose] public section

/-! Data invariants of the literal extraction writes. The helpers are
definitionally the constructor's original loop; no replacement table or
source certificate is supplied. Repeated writes to one selected coordinate
retain the same original output word. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeFieldRepresentation (GoldWord)

abbrev Buffers := List GoldWord × List GoldWord
def positions (dimension : ℕ) : List ℕ := (List.range (dimension-1)).map (fun i => i+1)
def initial (n : ℕ) (first : GoldWord) : Buffers :=
  ((List.replicate (2*n) 0).set 0 1,(List.replicate (2*n) 0).set 0 first)
def step (n : ℕ) (words : List GoldWord) (before : Buffers) (position : ℕ) : Option Buffers :=
  (words[position]?).map (fun value =>
    (before.1.set (n-position) 1,before.2.set (n-position) (NativeGoldArithmetic.neg value)))

theorem positions_mem (dimension position : ℕ) : position ∈ positions dimension ↔ 0 < position ∧ position < dimension := by
  simp only [positions,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨index,bound,rfl⟩
    omega
  · rintro ⟨positive,bound⟩
    exact ⟨position-1,by omega,by omega⟩
theorem step_spec (n : ℕ) (words : List GoldWord) (before after : Buffers) (position : ℕ)
    (computed : step n words before position = some after) :
    ∃ value, words[position]? = some value ∧
      after = (before.1.set (n-position) 1,before.2.set (n-position) (NativeGoldArithmetic.neg value)) := by
  obtain ⟨value,valueAt,same⟩ := Option.map_eq_some_iff.mp computed
  exact ⟨value,valueAt,same.symm⟩
theorem fold_lengths (n : ℕ) (words : List GoldWord) (indices : List ℕ) (before after : Buffers)
    (computed : indices.foldlM (step n words) before = some after) :
    after.1.length = before.1.length ∧ after.2.length = before.2.length := by
  induction indices generalizing before with
  | nil => cases Option.some.inj computed; exact ⟨rfl,rfl⟩
  | cons index rest ih =>
      obtain ⟨next,nextAt,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨_,_,same⟩ := step_spec _ _ _ _ _ nextAt
      have lengths := ih next later
      simpa only [same,List.length_set] using lengths
theorem fold_preserves (n : ℕ) (words : List GoldWord) (indices : List ℕ) (before after : Buffers) (position : ℕ)
    (computed : indices.foldlM (step n words) before = some after)
    (away : ∀ index ∈ indices, n-index ≠ position) :
    after.1[position]? = before.1[position]? ∧ after.2[position]? = before.2[position]? := by
  induction indices generalizing before with
  | nil => cases Option.some.inj computed; exact ⟨rfl,rfl⟩
  | cons index rest ih =>
      obtain ⟨next,nextAt,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨value,_,same⟩ := step_spec _ _ _ _ _ nextAt
      have earlier := away index List.mem_cons_self
      have tail := ih next later (fun i member => away i (List.mem_cons_of_mem _ member))
      simpa only [same,List.getElem?_set_ne earlier] using tail
theorem fold_retains (n : ℕ) (words : List GoldWord) (indices : List ℕ) (before after : Buffers)
    (index : ℕ) (value : GoldWord) (inside : index < n) (wordAt : words[index]? = some value)
    (maskBound : n-index < before.1.length) (targetBound : n-index < before.2.length)
    (maskAt : before.1[n-index]? = some 1) (targetAt : before.2[n-index]? = some (NativeGoldArithmetic.neg value))
    (computed : indices.foldlM (step n words) before = some after) :
    after.1[n-index]? = some 1 ∧ after.2[n-index]? = some (NativeGoldArithmetic.neg value) := by
  induction indices generalizing before with
  | nil => cases Option.some.inj computed; exact ⟨maskAt,targetAt⟩
  | cons position rest ih =>
      obtain ⟨next,nextAt,later⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨written,writtenAt,same⟩ := step_spec _ _ _ _ _ nextAt
      subst next
      refine ih _ (by simpa only [List.length_set] using maskBound) (by simpa only [List.length_set] using targetBound) ?_ ?_ later
      · rw [List.getElem?_set_of_lt _ _ maskBound]
        split
        · rfl
        · exact maskAt
      · rw [List.getElem?_set_of_lt _ _ targetBound]
        split
        · rename_i address
          have sameIndex : position = index := by omega
          subst position
          have sameValue := Option.some.inj (writtenAt.symm.trans wordAt)
          rw [sameValue]
        · exact targetAt
theorem fold_selected (n : ℕ) (words : List GoldWord) (indices : List ℕ) (before after : Buffers)
    (index : ℕ) (inside : index < n) (member : index ∈ indices)
    (maskBound : n-index < before.1.length) (targetBound : n-index < before.2.length)
    (computed : indices.foldlM (step n words) before = some after) :
    ∃ value, words[index]? = some value ∧ after.1[n-index]? = some 1 ∧
      after.2[n-index]? = some (NativeGoldArithmetic.neg value) := by
  obtain ⟨left,right,split⟩ := List.mem_iff_append.mp member
  rw [split,List.foldlM_append] at computed
  obtain ⟨prior,priorAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨next,nextAt,later⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨value,valueAt,same⟩ := step_spec _ _ _ _ _ nextAt
  have lengths := fold_lengths n words left before prior priorAt
  have maskBound : n-index < prior.1.length := by omega
  have targetBound : n-index < prior.2.length := by omega
  have selected := fold_retains n words right next after index value inside valueAt
    (by simpa only [same,List.length_set] using maskBound) (by simpa only [same,List.length_set] using targetBound)
    (by rw [same]; exact List.getElem?_set_eq_of_lt _ maskBound)
    (by rw [same]; exact List.getElem?_set_eq_of_lt _ targetBound) later
  exact ⟨value,valueAt,selected⟩

theorem extraction_origin (ctx : Input) (tables : Table × Table) (computed : NativeGoldKeySwitchTables.extraction ctx = some tables) :
    ctx.accumulator.val.length = 2*ctx.key.config.n.val ∧ ctx.outputA.val.length = ctx.key.config.lwe.val ∧
      ∃ first body bias lut buffers,
        ctx.outputA.val[0]? = some first ∧ ctx.accumulator.val[ctx.key.config.n.val]? = some body ∧
        NativeGoldPbsPublicInputs.lut ctx.key.config.n 1 = some lut ∧ lut[0]? = some bias ∧
        (positions ctx.key.config.lwe.val).foldlM (step ctx.key.config.n.val ctx.outputA.val) (initial ctx.key.config.n.val first) = some buffers ∧
        NativeGoldKeySwitchTables.checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val (buffers.1.set ctx.key.config.n.val 1) = some tables.1 ∧
        NativeGoldKeySwitchTables.checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val
          (buffers.2.set ctx.key.config.n.val (NativeGoldArithmetic.sub (NativeGoldArithmetic.sub ctx.outputB body) bias)) = some tables.2 := by
  unfold NativeGoldKeySwitchTables.extraction at computed
  dsimp only at computed
  split at computed
  · rename_i lengths
    obtain ⟨first,firstAt,rest⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨body,bodyAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨lut,lutAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨bias,biasAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨buffers,writes,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨mask,maskAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨target,targetAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨lengths.1,lengths.2,first,body,bias,lut,buffers,firstAt,bodyAt,lutAt,biasAt,writes,maskAt,targetAt⟩
  · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWrites

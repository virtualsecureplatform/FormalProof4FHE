module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
@[expose] public section

/-! Public negative-mask input and requested-output extraction tables. Raw
native negation and the two body subtractions remain ordered. No committed
table is an input or extracted witness. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeFieldRepresentation (GoldWord)

def checked (vars width : ℕ) (words : List GoldWord) : Option Table :=
  let table : Table := ⟨vars,width,words⟩
  if NativeGoldPackedFold.validate table then some table else none
def input (ctx : Input) : Option Table :=
  if ctx.accumulator.val.length = 2*ctx.key.config.n.val then
    let half := (ctx.accumulator.val.take ctx.key.config.n.val).map NativeGoldArithmetic.neg
    checked (ctx.parameters 3).numVariables.val (ctx.parameters 3).width.val (half++half)
  else none
def extraction (ctx : Input) : Option (Table × Table) :=
  let n := ctx.key.config.n.val
  let lwe := ctx.key.config.lwe.val
  if ctx.accumulator.val.length = 2*n ∧ ctx.outputA.val.length = lwe then
    (ctx.outputA.val[0]?).bind (fun first =>
      (ctx.accumulator.val[n]?).bind (fun body =>
        (NativeGoldPbsPublicInputs.lut ctx.key.config.n 1).bind (fun lut =>
          (lut[0]?).bind (fun bias =>
            let initialMask := (List.replicate (2*n) (0 : GoldWord)).set 0 1
            let initialTarget := (List.replicate (2*n) (0 : GoldWord)).set 0 first
            (((List.range (lwe-1)).map (fun i => i+1)).foldlM (fun (pair : List GoldWord × List GoldWord) i =>
              (ctx.outputA.val[i]?).map (fun value =>
                (pair.1.set (n-i) 1,pair.2.set (n-i) (NativeGoldArithmetic.neg value)))) (initialMask,initialTarget)).bind (fun (mask,target) =>
                  let mask := mask.set n 1
                  let target := target.set n (NativeGoldArithmetic.sub (NativeGoldArithmetic.sub ctx.outputB body) bias)
                  (checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val mask).bind (fun mask =>
                    (checked (ctx.parameters 0).numVariables.val (ctx.parameters 0).width.val target).map (mask,·)))))))
  else none

theorem checked_spec (vars width : ℕ) (words : List GoldWord) (table : Table) (computed : checked vars width words = some table) :
    table.numVars = vars ∧ table.width = width ∧ table.values = words ∧ NativeGoldPackedFold.validate table = true := by
  unfold checked at computed
  dsimp only at computed
  split at computed
  · cases Option.some.inj computed
    exact ⟨rfl,rfl,rfl,‹NativeGoldPackedFold.validate _ = true›⟩
  · cases computed
theorem input_spec (ctx : Input) (table : Table) (computed : input ctx = some table) :
    ctx.accumulator.val.length = 2*ctx.key.config.n.val ∧
      table.values = (ctx.accumulator.val.take ctx.key.config.n.val).map NativeGoldArithmetic.neg ++
        (ctx.accumulator.val.take ctx.key.config.n.val).map NativeGoldArithmetic.neg ∧
      table.numVars = (ctx.parameters 3).numVariables.val ∧ table.width = (ctx.parameters 3).width.val ∧
      NativeGoldPackedFold.validate table = true := by
  unfold input at computed
  split at computed
  · have facts := checked_spec _ _ _ _ computed
    exact ⟨‹_ = _›,facts.2.2.1,facts.1,facts.2.1,facts.2.2.2⟩
  · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables

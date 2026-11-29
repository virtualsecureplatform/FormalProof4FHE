module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
public import FormalProof4FHE.HasteBoots.NativeGoldArithmetic
@[expose] public section

/-! Native public NAND inputs: raw mask/body addition, canonical integer
modulus switching, public monomial plan, strided LUT writes and ordered
initial-accumulator updates. No plan or initial-state certificate is input. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
open NativeGoldPbsSetupWire (Config Statement)
open NativeGoldPbsValidation (checked power)
open NativeFieldRepresentation (GoldWord goldCanonical)
open NativeUsizeMessage (Usize)
open NativeFields (goldilocksModulus)

def switch (word : GoldWord) (after : Usize) : Option Usize :=
  if valid : after.val ≠ 0 ∧ after.val < goldilocksModulus then
    some ⟨((goldCanonical word*after.val+goldilocksModulus/2)/goldilocksModulus)%after.val,
      (Nat.mod_lt _ (Nat.pos_of_ne_zero valid.1)).trans after.isLt⟩
  else none

theorem numerator_fits (word : GoldWord) (after : Usize) (small : after.val < goldilocksModulus) :
    goldCanonical word*after.val+goldilocksModulus/2 < 2^128 := by
  have canonical := NativeFieldRepresentation.goldCanonical_lt word
  have bounds : goldCanonical word*after.val ≤ (goldilocksModulus-1)*(goldilocksModulus-1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact (Nat.add_le_add_right bounds _).trans_lt (by decide +kernel)

def switches (after : Usize) : List GoldWord → Option (List Usize)
  | [] => some []
  | word :: rest => (switch word after).bind (fun value => (switches after rest).map (value :: ·))

structure Plan where
  n : Usize
  rotations : List Usize
  paddedRounds : Usize

def plan (n : Usize) (mask : List GoldWord) : Option Plan := do
  let twice ← checked (2*n.val)
  let rotations ← switches twice mask
  if !power n.val || rotations.isEmpty || rotations.any (fun rotation => decide (twice.val ≤ rotation.val)) then none else do
    let padded ← checked (2^(NativeGoldBlockCode.nextLog rotations.length))
    let _ ← checked (n.val*padded.val*2)
    pure ⟨n,rotations,padded⟩

def stepped (first last stride : ℕ) : List ℕ :=
  (List.range ((last-first)/stride + if (last-first)%stride = 0 then 0 else 1)).map (fun offset => first+offset*stride)

def low : GoldWord := ⟨goldilocksModulus/8,by decide⟩

def lut (n stride : Usize) : Option (List GoldWord) :=
  if !power n.val || stride.val = 0 then none else
    let middle := n.val/2+n.val/4
    let first := (stepped 0 middle stride.val).foldl (fun data index => data.set index low) (List.replicate n.val 0)
    some ((stepped middle n.val stride.val).foldl (fun data index => data.set index (NativeGoldArithmetic.neg low)) first)

def accumulate (n rotation : ℕ) : List (GoldWord × ℕ) → List GoldWord → Option (List GoldWord)
  | [],current => some current
  | (value,index) :: rest,current =>
      let position := (index+rotation)%(2*n)
      let slot := if position < n then n+position else position
      (current[slot]?).bind (fun prior =>
        accumulate n rotation rest (current.set slot (if position < n then NativeGoldArithmetic.add prior value else NativeGoldArithmetic.sub prior value)))

def initial (table : List GoldWord) (body : GoldWord) : Option (List GoldWord) := do
  let twice ← checked (2*table.length)
  if !power table.length then none else do
    let switched ← switch body twice
    accumulate table.length ((twice.val-switched.val)%twice.val) table.zipIdx (List.replicate twice.val 0)

structure Output where
  mask : List GoldWord
  plan : Plan
  lut : List GoldWord
  initial : List GoldWord

def build (config : Config) (statement : Statement) : Option Output :=
  if statement.leftA.val.length ≠ config.lwe.val ∨ statement.rightA.val.length ≠ config.lwe.val ∨
      statement.outputA.val.length ≠ config.lwe.val then none else do
    let mask := (statement.leftA.val.zip statement.rightA.val).map (fun pair => NativeGoldArithmetic.add pair.1 pair.2)
    let plan ← plan config.n mask
    let table ← lut config.n config.lutStep
    let initial ← initial table (NativeGoldArithmetic.add statement.leftB statement.rightB)
    pure ⟨mask,plan,table,initial⟩

theorem switches_length (after : Usize) (words : List GoldWord) (output : List Usize)
    (computed : switches after words = some output) : output.length = words.length := by
  induction words generalizing output with
  | nil => cases Option.some.inj computed; rfl
  | cons word rest ih =>
      obtain ⟨value,_,mapped⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨tail,later,same⟩ := Option.map_eq_some_iff.mp mapped
      cases same
      exact congrArg Nat.succ (ih tail later)

theorem accumulate_length (n rotation : ℕ) (items : List (GoldWord × ℕ)) (input output : List GoldWord)
    (computed : accumulate n rotation items input = some output) : output.length = input.length := by
  induction items generalizing input with
  | nil => cases Option.some.inj computed; rfl
  | cons item rest ih =>
      obtain ⟨_,_,later⟩ := Option.bind_eq_some_iff.mp computed
      exact (ih _ later).trans (List.length_set ..)

theorem accumulate_total (n rotation : ℕ) (positive : 0 < n) (items : List (GoldWord × ℕ))
    (input : List GoldWord) (size : input.length = 2*n) :
    ∃ output, accumulate n rotation items input = some output ∧ output.length = 2*n := by
  induction items generalizing input with
  | nil => exact ⟨input,rfl,size⟩
  | cons item rest ih =>
      let position := (item.2+rotation)%(2*n)
      let slot := if position < n then n+position else position
      have positionBound : position < 2*n := Nat.mod_lt _ (by omega)
      have inside : slot < input.length := by dsimp only [slot]; split <;> omega
      let prior := input[slot]'inside
      let next := input.set slot (if position < n then NativeGoldArithmetic.add prior item.1 else NativeGoldArithmetic.sub prior item.1)
      obtain ⟨output,later,outputSize⟩ := ih next (by simpa only [next,List.length_set] using size)
      refine ⟨output,?_,outputSize⟩
      change (input[slot]?).bind (fun prior => accumulate n rotation rest
        (input.set slot (if position < n then NativeGoldArithmetic.add prior item.1 else NativeGoldArithmetic.sub prior item.1))) = some output
      rw [List.getElem?_eq_getElem inside,Option.bind_some]
      exact later

private theorem set_fold_length (indices : List ℕ) (word : GoldWord) (input : List GoldWord) :
    (indices.foldl (fun data index => data.set index word) input).length = input.length := by
  induction indices generalizing input with
  | nil => rfl
  | cons index rest ih => rw [List.foldl_cons,ih,List.length_set]

theorem lut_length (n stride : Usize) (table : List GoldWord) (computed : lut n stride = some table) :
    table.length = n.val := by
  unfold lut at computed
  split at computed
  · cases computed
  · cases Option.some.inj computed
    rw [set_fold_length,set_fold_length,List.length_replicate]

theorem initial_length (table : List GoldWord) (body : GoldWord) (output : List GoldWord)
    (computed : initial table body = some output) : output.length = 2*table.length := by
  obtain ⟨twice,twiceAt,next⟩ := Option.bind_eq_some_iff.mp computed
  split at next
  · cases next
  · obtain ⟨_,_,initialized⟩ := Option.bind_eq_some_iff.mp next
    rw [accumulate_length _ _ _ _ _ initialized,List.length_replicate]
    exact NativeGoldPbsValidation.checked_spec _ _ twiceAt

theorem build_spec (config : Config) (statement : Statement) (output : Output) (computed : build config statement = some output) :
    statement.leftA.val.length = config.lwe.val ∧ statement.rightA.val.length = config.lwe.val ∧ statement.outputA.val.length = config.lwe.val ∧
      output.mask = (statement.leftA.val.zip statement.rightA.val).map (fun pair => NativeGoldArithmetic.add pair.1 pair.2) ∧
      plan config.n output.mask = some output.plan ∧ lut config.n config.lutStep = some output.lut ∧
      initial output.lut (NativeGoldArithmetic.add statement.leftB statement.rightB) = some output.initial := by
  unfold build at computed
  split at computed
  · cases computed
  · rename_i lengths
    simp only [not_or,not_not] at lengths
    obtain ⟨plan,planAt,next⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨table,tableAt,next⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨initial,initialAt,same⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj same
    exact ⟨lengths.1,lengths.2.1,lengths.2.2,rfl,planAt,tableAt,initialAt⟩

end FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs

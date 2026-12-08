namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open Aeneas Aeneas.Std Result

/-- All sixteen native component numbers select the model's gadget half
and its digit, retaining the original order within each half. -/
theorem blind_component_at {T : Type} (negative positive : Slice T)
    (hn : negative.val.length = 8) (hp : positive.val.length = 8)
    (half : Bool) (digit : Fin 8) (component : Std.Usize)
    (slot : component.val = ConstructedGoldPbsBlindSplit.slot half digit) :
    statement.blind_component negative positive component 8#usize =
      ok ((if half then positive else negative).val[digit.val]'(by cases half <;> simp [hn,hp])) := by
  obtain ⟨i,rem,hi⟩ := WP.spec_imp_exists (UScalar.rem_spec component (y := 8#usize) (by decide))
  change i.val = component.val % 8 at hi
  have small := digit.isLt
  cases half <;> simp only [ConstructedGoldPbsBlindSplit.slot,Bool.false_eq_true,↓reduceIte,Nat.zero_add] at slot ⊢
  · have left : component < 8#usize := by scalar_tac
    obtain ⟨x,load,atI⟩ := WP.spec_imp_exists (Slice.index_usize_spec negative i (by change i.val < negative.val.length; omega))
    simp only [statement.blind_component,left,↓reduceIte,rem,load,bind_tc_ok]
    rw [atI]
    congr 2
    omega
  · have right : ¬ component < 8#usize := by scalar_tac
    obtain ⟨x,load,atI⟩ := WP.spec_imp_exists (Slice.index_usize_spec positive i (by change i.val < positive.val.length; omega))
    simp only [statement.blind_component,right,↓reduceIte,rem,load,bind_tc_ok]
    rw [atI]
    congr 2
    omega

/-- Starting with the loop index gives precisely the half and level used
by the modeled blindFamily commitment builder. -/
theorem blind_component_index {T : Type} (negative positive : Slice T)
    (hn : negative.val.length = 8) (hp : positive.val.length = 8)
    (component : Std.Usize) (live : component.val < 16) :
    let half := decide (8 ≤ component.val)
    let digit : Fin 8 := ⟨component.val % 8, Nat.mod_lt _ (by decide)⟩
    statement.blind_component negative positive component 8#usize =
      ok ((if half then positive else negative).val[digit.val]'(by split <;> simp [hn,hp])) := by
  apply blind_component_at negative positive hn hp
  unfold ConstructedGoldPbsBlindSplit.slot
  split <;> simp_all <;> omega

/-- Factoring the extracted loop body preserves successes, errors and divergence. -/
theorem blind_component_row_eq {T : Type} (c : core.marker.Copy T) (v : Slice T)
    (n half row : Std.Usize) (negative positive : Slice (Slice T × Slice T))
    (component d : Std.Usize) :
    statement.blind_component_row c v n half row negative positive component d =
      (do let p ← statement.blind_component negative positive component d
          statement.blind_copy_row c v n half row p.1 p.2) := by
  by_cases h : component < d <;>
    simp [statement.blind_component_row,statement.blind_component,statement.blind_copy_row,
      h]

/-- Compose native component selection and both native copies. The source
interface is the pair of NTT gadget arrays returned by the public-key row. -/
theorem blind_component_write_read {T : Type} [Inhabited T] (c : core.marker.Copy T)
    (value : T → NativeFields.Goldilocks) (v : Slice T)
    (negative positive : Slice (Slice T × Slice T))
    (hn : negative.val.length = 8) (hp : positive.val.length = 8)
    (key : ConstructedGoldPbsExternalSetup.Key) (psi : NativeFields.Goldilocks)
    (row : Std.Usize) (active : row.val < 728) (allocated : v.length = 2097152)
    (half : Bool) (digit : Fin 8) (component : Std.Usize)
    (slot : component.val = ConstructedGoldPbsBlindSplit.slot half digit)
    (inputs : ∀ (h : Bool) (l : Fin 8),
      let p := (if h then positive else negative).val[l.val]'(by cases h <;> simp [hn,hp])
      p.1.length = 1024 ∧ p.2.length = 1024 ∧ ∀ i : Fin 1024,
        value p.1.val[i.val]! = BlindRotationNTT.transform 10 psi (key.blind ⟨row.val,active⟩ h l false) i ∧
        value p.2.val[i.val]! = BlindRotationNTT.transform 10 psi (key.blind ⟨row.val,active⟩ h l true) i) :
    ∃ out, statement.blind_component_row c v 1024#usize 1048576#usize row
      negative positive component 8#usize = ok out ∧
      ∀ i : Fin 1024,
        let rows := fun r target => BlindRotationNTT.transform 10 psi (key.blind r half digit target)
        let j := row.val * 1024 + i.val
        value out[j]! = ConstructedGoldPbsBlindSetup.line rows j ∧
        value out[1048576+j]! = ConstructedGoldPbsBlindSetup.line rows (1048576+j) := by
  rw [blind_component_row_eq,blind_component_at negative positive hn hp half digit component slot]
  obtain ⟨la,lb,fields⟩ := inputs half digit
  exact blind_write_read c value v _ _ _ row active allocated la lb fields

end HasteBootsExtractedStatement

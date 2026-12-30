module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupCheck

@[expose] public section
/-! The canonical file is the concatenation of the six plans in their two contiguous role ranges. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Parameters (limb limb_len offset)
variable (a : Setup)

def stageWords (i : Fin 6) := List.ofFn (Parameters.layout i (a i))
def allWords := List.ofFn (Parameters.assemble.symm a)
def words (role : Bool) := (indices role).flatMap (stageWords a)

theorem ordered (i : Fin 6) :
    Parameters.layout i (a i) = fun j =>
      Parameters.assemble.symm a (finSigmaFinEquiv (n := Parameters.count) ⟨i,j⟩) := by
  have eq := Parameters.stage_order (Parameters.assemble.symm a) i
  rwa [Equiv.apply_symm_apply] at eq

theorem stage_length (i : Fin 6) : (stageWords a i).length = Parameters.count i :=
  List.length_ofFn

theorem words_length (role : Bool) : (words a role).length = wordCount role := by
  cases role <;> simp only [words,wordCount,indices,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_nil,stage_length,List.map_cons,List.map_nil,
    List.sum_cons,List.sum_nil]

theorem bound (i : Fin 6) : offset i + Parameters.count i ≤ Parameters.total := by
  rw [Parameters.total_eq]
  fin_cases i <;> decide +kernel

theorem take_part {k : ℕ} (f : Fin n → Goldilocks) (g : Fin k → Goldilocks) (u : ℕ)
    (ok : u+k ≤ n) (agree : ∀ i, g i = f ⟨u+i.val,by have := i.isLt; omega⟩) :
    ((List.ofFn f).drop u).take k = List.ofFn g := by
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,List.length_ofFn,List.length_ofFn,min_eq_left (by omega)]
  intro i _ h
  rw [List.getElem_take,List.getElem_drop,List.getElem_ofFn,List.getElem_ofFn,agree]

theorem chunk_at (i : Fin 6) :
    ((allWords a).drop (offset i)).take (Parameters.count i) = stageWords a i := by
  apply take_part _ _ _ (bound i)
  intro j
  rw [ordered]
  refine congrArg (Parameters.assemble.symm a) (Fin.ext ?_)
  rw [finSigmaFinEquiv_apply]
  rfl

theorem suffix (i : Fin 6) :
    (allWords a).drop (offset i) =
      stageWords a i ++ (allWords a).drop (offset i + Parameters.count i) := by
  have eq := List.take_append_drop (Parameters.count i) ((allWords a).drop (offset i))
  rw [chunk_at,List.drop_drop] at eq
  exact eq.symm


theorem ordered_words :
    allWords a = words a false ++ words a true := by
  let f (i : ℕ) := (allWords a).drop i
  have step (i : Fin 6) :
      f (offset i) = stageWords a i ++ f (offset i + Parameters.count i) := suffix a i
  have first : allWords a = f (offset 0) := by
    rw [show offset 0 = 0 by decide +kernel]
    exact (List.drop_zero ..).symm
  have last : f (offset 5 + Parameters.count 5) = [] := by
    apply List.drop_eq_nil_of_le
    rw [allWords,List.length_ofFn,Parameters.total_eq]
    decide +kernel
  rw [first,
    step 0,show offset 0 + Parameters.count 0 = offset 1 by decide +kernel,
    step 1,show offset 1 + Parameters.count 1 = offset 2 by decide +kernel,
    step 2,show offset 2 + Parameters.count 2 = offset 3 by decide +kernel,
    step 3,show offset 3 + Parameters.count 3 = offset 4 by decide +kernel,
    step 4,show offset 4 + Parameters.count 4 = offset 5 by decide +kernel,
    step 5,last]
  simp only [words,indices,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc]

def inputWords (role : Bool) := (words a role).map limb

def roleBytes (role : Bool) := (words a role).flatMap limb

theorem role_size (role : Bool) : (roleBytes a role).length = 8*wordCount role := by
  rw [roleBytes,← words_length a role]
  generalize words a role = ws
  induction ws with
  | nil => rfl
  | cons u us ih => rw [List.flatMap_cons,List.length_append,limb_len,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem file_order : Parameters.file a = roleBytes a false ++ roleBytes a true := by
  change (allWords a).flatMap limb = _
  rw [ordered_words,List.flatMap_append]
  rfl

theorem pieces_role (role : Bool) : pieces (roleBytes a role) = inputWords a role := by
  rw [pieces,role_size,Nat.mul_comm,Nat.mul_div_cancel _ (by decide : 0 < 8),← words_length a role]
  exact lanes_limbs _

theorem select_role (role : Bool) :
    let x := Parameters.file a
    pieces (if role then x.drop (8*wordCount false) else x.take (8*wordCount false)) =
      inputWords a role := by
  dsimp only
  rw [file_order,← role_size a false,List.drop_left,List.take_left]
  cases role
  · rw [ite_eq_right (by decide : ¬ false = true)]
    exact pieces_role a false
  · rw [ite_eq_left rfl]
    exact pieces_role a true

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.NativeGoldLagrangeWeights
public import FormalProof4FHE.HasteBoots.NativeGoldPackedZeroWire
@[expose] public section

/-! Literal packed batch zip updates. Each matched original message is
interpolated at every original raw lane challenge. Missing messages leave
later claims untouched and extra messages are ignored, as in native code;
the preflight count invariant eliminates those malformed cases separately. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate
open NativeFieldRepresentation (GoldWord goldValue)
open NativeFields (Goldilocks goldilocksModulus)
open NativeGoldPackedZeroWire (Row)

def evaluate (message : Row) (challenges : List GoldWord) : Option (List GoldWord) :=
  challenges.mapM (NativeGoldBaseInterpolation.interpolate message.val)

def update : List (List GoldWord) → List Row → List GoldWord → Option (List (List GoldWord))
  | [],_,_ => some []
  | expected,[],_ => some expected
  | _::expected,message::messages,challenges =>
      (evaluate message challenges).bind (fun values =>
        (update expected messages challenges).map (fun rest => values::rest))

theorem update_length (expected : List (List GoldWord)) (messages : List Row) (challenges : List GoldWord)
    (output : List (List GoldWord)) (computed : update expected messages challenges = some output) :
    output.length = expected.length := by
  induction expected generalizing messages output with
  | nil => have same := Option.some.inj computed; subst output; rfl
  | cons prior expected ih =>
      cases messages with
      | nil => have same := Option.some.inj computed; subst output; rfl
      | cons message messages =>
          obtain ⟨values,_,mapped⟩ := Option.bind_eq_some_iff.mp computed
          obtain ⟨rest,read,same⟩ := Option.map_eq_some_iff.mp mapped
          cases same
          exact congrArg Nat.succ (ih messages rest read)

theorem update_related (expected : List (List GoldWord)) (messages : List Row) (challenges : List GoldWord)
    (output : List (List GoldWord)) (count : expected.length = messages.length)
    (computed : update expected messages challenges = some output) :
    List.Forall₂ (fun message values => evaluate message challenges = some values) messages output := by
  induction expected generalizing messages output with
  | nil =>
      have empty : messages = [] := List.length_eq_zero_iff.mp count.symm
      subst messages
      have same := Option.some.inj computed
      subst output
      exact .nil
  | cons prior expected ih =>
      cases messages with
      | nil => simp only [List.length_cons,List.length_nil] at count; omega
      | cons message messages =>
          obtain ⟨values,read,mapped⟩ := Option.bind_eq_some_iff.mp computed
          obtain ⟨rest,readRest,same⟩ := Option.map_eq_some_iff.mp mapped
          cases same
          exact .cons read (ih messages rest (by simpa only [List.length_cons,Nat.add_right_cancel_iff] using count) readRest)

noncomputable section

/-- The actual received vector supplies its own polynomial; every output
coordinate uses that same message and the original lane's raw challenge. -/
theorem evaluate_value (degree : ℕ) (message : Row) (width : message.val.length = degree+1)
    (small : degree < goldilocksModulus) {lanes : ℕ} (challenges : Fin lanes → GoldWord) :
    (evaluate message (List.ofFn challenges)).map (List.map goldValue) = some (List.ofFn (fun lane =>
      (NativeGoldBaseInterpolation.polynomial degree message.val width).eval (goldValue (challenges lane)))) := by
  have actual := NativeGoldLagrangeWeights.mapM_project (List.ofFn challenges)
    (NativeGoldBaseInterpolation.interpolate message.val) goldValue
    (fun point => (NativeGoldBaseInterpolation.polynomial degree message.val width).eval (goldValue point))
    (fun point _ => NativeGoldBaseInterpolation.interpolate_polynomial degree message.val width small point)
  simpa only [evaluate,List.map_ofFn,Function.comp_def] using actual

theorem evaluate_complete (degree : ℕ) (message : Row) (width : message.val.length = degree+1)
    (small : degree < goldilocksModulus) {lanes : ℕ} (challenges : Fin lanes → GoldWord) :
    ∃ output, evaluate message (List.ofFn challenges) = some output ∧
      output.map goldValue = List.ofFn (fun lane =>
        (NativeGoldBaseInterpolation.polynomial degree message.val width).eval (goldValue (challenges lane))) :=
  Option.map_eq_some_iff.mp (evaluate_value degree message width small challenges)

end
end FormalProof4FHE.HasteBoots.NativeGoldPackedBatchUpdate

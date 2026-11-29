module
public import FormalProof4FHE.HasteBoots.NativeGoldPackedChallengePair
@[expose] public section

/-! Literal `packed_zero::evaluate_public_equality`. Original mixing columns
are propagated through only the tail query. Every raw multiply/add keeps
native operand order. Failed unchecked matrix/vector/point accesses are
explicit `none`; zip accumulation retains unmatched total entries. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality
open NativeFieldRepresentation (GoldWord)
open NativeGoldCoefficientsQuery (Pair)
open NativeGoldArithmetic (add sub mul)

def blend (point : GoldWord) (zero one : List GoldWord) : List GoldWord :=
  (zero.zip one).map (fun pair => add (mul (sub 1 point) pair.1) (mul point pair.2))

def addVector : List GoldWord → List GoldWord → List GoldWord
  | [],_ => []
  | total,[] => total
  | head::rest,value::values => add head value :: addVector rest values

def step (width : ℕ) (point : GoldWord) (pair : Pair) (vector : List GoldWord) : Option (List GoldWord) :=
  (NativeGoldMatrix.apply width pair.zero vector).bind (fun zero =>
    (NativeGoldMatrix.apply width pair.one vector).map (fun one => blend point zero one))

def walk (width : ℕ) (points : List GoldWord) : List Pair → ℕ → List GoldWord → Option (List GoldWord)
  | [],_,vector => some vector
  | pair::tail,index,vector => (points[index]?).bind (fun point =>
      (step width point pair vector).bind (fun next => walk width points tail (index+1) next))

def column (width : ℕ) (mixing : List GoldWord) (index : Fin width) : Option (List GoldWord) :=
  (List.ofFn (fun lane : Fin width => lane)).mapM (fun lane => mixing[lane.val*width+index.val]?)

def columns (width : ℕ) (points : List (List GoldWord)) (mixing : List GoldWord) (tail : List Pair) :
    List (Fin width) → List GoldWord → Option (List GoldWord)
  | [],total => some total
  | index::rest,total => (points[index.val]?).bind (fun point =>
      (column width mixing index).bind (fun vector =>
        (walk width point tail 0 vector).bind (fun result => columns width points mixing tail rest (addVector total result))))

def evaluate (width : ℕ) (points : List (List GoldWord)) (mixing : List GoldWord) (tail : List Pair) : Option (List GoldWord) :=
  columns width points mixing tail (List.ofFn (fun lane : Fin width => lane)) (List.replicate width 0)

theorem blend_length (point : GoldWord) (zero one : List GoldWord) :
    (blend point zero one).length = min zero.length one.length := by
  simp only [blend,List.length_map,List.length_zip]

theorem addVector_length (total vector : List GoldWord) : (addVector total vector).length = total.length := by
  induction total generalizing vector with
  | nil => rfl
  | cons head rest ih =>
      cases vector with
      | nil => rfl
      | cons value values => exact congrArg Nat.succ (ih values)

theorem step_length (width : ℕ) (point : GoldWord) (pair : Pair) (vector output : List GoldWord)
    (computed : step width point pair vector = some output) : output.length = width := by
  obtain ⟨zero,zeroRead,mapped⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨one,oneRead,same⟩ := Option.map_eq_some_iff.mp mapped
  cases same
  rw [blend_length,NativeGoldMatrix.apply_length width pair.zero vector zero zeroRead,
    NativeGoldMatrix.apply_length width pair.one vector one oneRead,Nat.min_self]

theorem walk_length (width : ℕ) (points : List GoldWord) (tail : List Pair) (index : ℕ)
    (vector output : List GoldWord) (size : vector.length = width)
    (computed : walk width points tail index vector = some output) : output.length = width := by
  induction tail generalizing index vector with
  | nil => have same := Option.some.inj computed; subst output; exact size
  | cons pair tail ih =>
      obtain ⟨point,_,rest⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨next,advanced,later⟩ := Option.bind_eq_some_iff.mp rest
      exact ih (index+1) next (step_length width point pair vector next advanced) later

theorem columns_length (width : ℕ) (points : List (List GoldWord)) (mixing : List GoldWord) (tail : List Pair)
    (indices : List (Fin width)) (total output : List GoldWord)
    (computed : columns width points mixing tail indices total = some output) : output.length = total.length := by
  induction indices generalizing total with
  | nil => have same := Option.some.inj computed; subst output; rfl
  | cons index rest ih =>
      obtain ⟨point,_,first⟩ := Option.bind_eq_some_iff.mp computed
      obtain ⟨vector,_,second⟩ := Option.bind_eq_some_iff.mp first
      obtain ⟨result,_,later⟩ := Option.bind_eq_some_iff.mp second
      exact (ih (addVector total result) later).trans (addVector_length total result)

theorem evaluate_length (width : ℕ) (points : List (List GoldWord)) (mixing : List GoldWord) (tail : List Pair)
    (output : List GoldWord) (computed : evaluate width points mixing tail = some output) : output.length = width := by
  have actual := columns_length width points mixing tail _ _ output computed
  simpa only [List.length_replicate] using actual

end FormalProof4FHE.HasteBoots.NativeGoldPackedPublicEquality

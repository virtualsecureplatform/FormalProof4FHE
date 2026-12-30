module
public import FormalProof4FHE.HasteBoots.HayateSwitchPrimeForward

@[expose] public section
/-! Execute ConcreteTable::transform_slice on the exact mutable
buffer. The plan consumes checked canonical words. Both runtime
feature choices execute their extracted prime64 kernels. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Native
open NativeFields NativeFieldRepresentation
open NativeGoldSolinas (Word canonical raw)
open Source.Code (Entry Path Total)

def ofList (xs : List GoldWord) := array xs.length (fun i => xs[i]?.getD 0)

theorem words_list (xs : List GoldWord) : words (ofList xs) = some xs := by
  rw [ofList,words_array,toList]
  refine congrArg some (Eq.trans ?_ (List.ofFn_get xs))
  congr 1
  funext i
  rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
  rfl

def integer (wide : Bool) (d : ℕ) (w : Word) (v : V) : Option V := do
  let xs ← words v
  if xs.length = 2^d then
    let ys ← xs.mapM asWord
    let out ← Prime.forward wide d w ys
    pure (ofList (out.map raw))
  else none

theorem integer_eq (wide : Bool) (d : ℕ) (w : Word) (x : Seq) (lo : 5 ≤ d) (hi : d ≤ 19) :
    integer wide d w (array (2^d) (partialRow x (2^d))) =
      some (ofList (NativeGoldNtt.forwardData d w (toList (2^d) x))) := by
  rw [integer,words_array,prefix_eq,Option.bind_eq_bind,Option.bind_some]
  have size : (toList (2^d) x).length = 2^d := List.length_ofFn
  rw [List.length_map,size,ite_eq_left rfl,valid,Option.bind_eq_bind,Option.bind_some]
  rw [Prime.forward_eq _ _ _ _ lo hi (by rw [List.length_map,size])]
  rfl

def setSlice (m : Locals Data Unit) (p : ℕ) (f : V → Option V) : Reply Data Unit :=
  (f (m.slots p)).map (fun v => (Cell.absent,m.write p v))

def planVM (wide : Bool) : VM :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 511,[.ptr p] => setSlice m p normalized
    | 545,[.ptr p] => some (.ptr p,m)
    | 546,[v,.ptr p] => do
      let .word d := v.field 0 | none
      let .custom w := v.field 1 | none
      setSlice m p (integer wide d w)
    | _,_ => none⟩

def descriptor (d : ℕ) (w : Word) : V :=
  .pair .empty (.pair (.word d) (.custom w))

def input (d : ℕ) (w : Word) := [descriptor d w,Code.borrow Code.planTransform]

def execute (wide : Bool) (d : ℕ) (w : Word) (v : V) :=
  Code.mutate (planVM wide) Code.planTransform 3 (input d w) v ()

theorem execute_eq (wide : Bool) (d : ℕ) (w : Word) (x : Seq) (lo : 5 ≤ d) (hi : d ≤ 19) :
    execute wide d w (array (2^d) x) =
      some (.absent,ofList (NativeGoldNtt.forwardData d w (toList (2^d) x)),()) := by
  let p := Code.planTransform
  let xs := Code.external p (input d w) (array (2^d) x)
  let m := Code.before (planVM wide) p 0 xs ()
  have first : Code.invoke (planVM wide) p 1 xs () =
      Code.resume 3 2 ((normalized (array (2^d) x)).map
        (fun v => (.absent,m.write 10 v))) := rfl
  rw [normalized_eq _ _ (Nat.pow_lt_pow_right (by decide) (show d < 64 by omega))] at first
  rw [execute,Code.mutate,show (3 : ℕ) = 1+2 from rfl,Code.invoke_add,first]
  let e : Frame := ⟨2,[],()⟩
  let y := array (2^d) (partialRow x (2^d))
  let b := ((m.write 10 y).write 3 .absent).slots
  let k := e.before (planVM wide) p b 1
  change Code.observe (planVM wide) p (Code.resume 5 6
    ((integer wide d w y).map (fun v => (.absent,k.write 10 v)))) = _
  rw [integer_eq _ _ _ _ lo hi]
  rfl

/-- The release route chooses one representative feature answer.
The theorem below is parametric in that answer. -/
def forward (d : ℕ) (w : Word) (x : Seq) (wide : Bool := true) : Option (List GoldWord) := do
  let (_,v,_) ← execute wide d w (array (2^d) x)
  words v

theorem forward_eq (d : ℕ) (w : Word) (x : Seq) (lo : 5 ≤ d) (hi : d ≤ 19)
    (wide : Bool := true) :
    forward d w x wide = some (NativeGoldNtt.forwardData d w (toList (2^d) x)) := by
  rw [forward,execute_eq wide d w x lo hi,Option.bind_eq_bind,Option.bind_some]
  exact words_list _

theorem feature_independent (d : ℕ) (w : Word) (x : Seq) (lo : 5 ≤ d) (hi : d ≤ 19) :
    forward d w x true = forward d w x false := by
  rw [forward_eq _ _ _ lo hi true,forward_eq _ _ _ lo hi false]

end Native
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

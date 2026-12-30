module
public import FormalProof4FHE.HasteBoots.HayateSwitchNativeInput

@[expose] public section
/-! Execute ConcreteTable::transform_slice on the exact mutable
buffer. The external plan call consumes only checked canonical words,
and runs the existing scalar prime64 forward model. -/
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

def integer (d : ℕ) (w : Word) (v : V) : Option V := do
  let xs ← words v
  if xs.length = 2^d then
    let ys ← xs.mapM asWord
    pure (ofList ((NativeGoldNtt.depthFirst d 0 0 (NativeGoldNtt.twiddles d w) ys).map raw))
  else none

theorem integer_eq (d : ℕ) (w : Word) (x : Seq) :
    integer d w (array (2^d) (partialRow x (2^d))) =
      some (ofList (NativeGoldNtt.forwardData d w (toList (2^d) x))) := by
  rw [integer,words_array,prefix_eq,Option.bind_eq_bind,Option.bind_some]
  have size : (toList (2^d) x).length = 2^d := List.length_ofFn
  rw [List.length_map,size,ite_eq_left rfl,valid]
  rfl

def setSlice (m : Locals Data Unit) (p : ℕ) (f : V → Option V) : Reply Data Unit :=
  (f (m.slots p)).map (fun v => (Cell.absent,m.write p v))

def planVM : VM :=
  ⟨Code.sexticGlobal,fun id xs m =>
    match id,xs with
    | 511,[.ptr p] => setSlice m p normalized
    | 545,[.ptr p] => some (.ptr p,m)
    | 546,[v,.ptr p] => do
      let .word d := v.field 0 | none
      let .custom w := v.field 1 | none
      setSlice m p (integer d w)
    | _,_ => none⟩

def descriptor (d : ℕ) (w : Word) : V :=
  .pair .empty (.pair (.word d) (.custom w))

def input (d : ℕ) (w : Word) := [descriptor d w,Code.borrow Code.planTransform]

def execute (d : ℕ) (w : Word) (v : V) :=
  Code.mutate planVM Code.planTransform 3 (input d w) v ()

theorem execute_eq (d : ℕ) (w : Word) (x : Seq) (fit : d < 64) :
    execute d w (array (2^d) x) =
      some (.absent,ofList (NativeGoldNtt.forwardData d w (toList (2^d) x)),()) := by
  let p := Code.planTransform
  let xs := Code.external p (input d w) (array (2^d) x)
  let m := Code.before planVM p 0 xs ()
  have first : Code.invoke planVM p 1 xs () =
      Code.resume 3 2 ((normalized (array (2^d) x)).map
        (fun v => (.absent,m.write 10 v))) := rfl
  rw [normalized_eq _ _ (Nat.pow_lt_pow_right (by decide) fit)] at first
  rw [execute,Code.mutate,show (3 : ℕ) = 1+2 from rfl,Code.invoke_add,first]
  let e : Frame := ⟨2,[],()⟩
  let y := array (2^d) (partialRow x (2^d))
  let b := ((m.write 10 y).write 3 .absent).slots
  let k := e.before planVM p b 1
  change Code.observe planVM p (Code.resume 5 6
    ((integer d w y).map (fun v => (.absent,k.write 10 v)))) = _
  rw [integer_eq]
  rfl

def forward (d : ℕ) (w : Word) (x : Seq) : Option (List GoldWord) := do
  let (_,v,_) ← execute d w (array (2^d) x)
  words v

theorem forward_eq (d : ℕ) (w : Word) (x : Seq) (fit : d < 64) :
    forward d w x = some (NativeGoldNtt.forwardData d w (toList (2^d) x)) := by
  rw [forward,execute_eq d w x fit,Option.bind_eq_bind,Option.bind_some]
  exact words_list _

end Native
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

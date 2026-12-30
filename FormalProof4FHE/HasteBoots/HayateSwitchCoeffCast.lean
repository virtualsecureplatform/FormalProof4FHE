module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFieldCast
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffScale

@[expose] public section
/-! The release slice conversion calls try_into on the actual
length. A malformed slice fails before it can be interpreted as a
sextic. Reading a well-formed slice preserves all six raw words. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Arithmetic
open NativeFields NativeFieldRepresentation NativeGoldArithmetic
open HayateGoldSix (K)
open HayateGoldSix.Lazy
open Wire (Sextic value sextic value_sextic)

namespace Coeff
open Source.Code (Entry Path Total)

def convert (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 551,[.vector n get] =>
    if n = 6 then some (ext (.vector 6 get)) else some (.present .empty)
  | 552,[_] => some .empty
  | _,_ => none

def copy (id : ℕ) (xs : List V) :=
  if id = 526 then Code.evaluate (Code.plain convert) Code.fieldCopy 4 xs else none

def words (xs : List GoldWord) : V := .vector xs.length fun i => gold (xs[i]?.getD 0).val

def readSlice (xs : List GoldWord) :=
  (Code.evaluate (Code.plain copy) Code.fieldRead 2 [words xs]).map result

def raw (xs : List GoldWord) : Sextic := fun d => xs[d.val]?.getD 0

theorem read_ok (xs : List GoldWord) (len : xs.length = 6) :
    readSlice xs = some (value (raw xs)) := by
  let f := fun i : ℕ => gold (xs[i]?.getD 0).val
  rw [readSlice,words,len]
  change some (value (unpackRow (.vector 6 f))) = _
  congr 2
  apply unpack_eq
  intro d
  fin_cases d <;> rfl

theorem read_error (xs : List GoldWord) (len : xs.length ≠ 6) : readSlice xs = none := by
  let vm := Code.plain convert
  let args := [words xs]
  let m := Code.before vm Code.fieldCopy 0 args ()
  have h : Code.invoke vm Code.fieldCopy 1 args () = Code.resume 2 2
      ((if xs.length = 6 then some (ext (.vector 6 fun i => gold (xs[i]?.getD 0).val))
        else some (.present .empty)).map (·,m)) := by rfl
  rw [ite_eq_right len] at h
  have no : copy 526 args = none := by
    rw [copy,ite_eq_left rfl,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 3,h]
    rfl
  let outer := Code.plain copy
  let loc := Code.before outer Code.fieldRead 0 args ()
  have h' : Code.invoke outer Code.fieldRead 1 args () =
      Code.resume 0 2 ((copy 526 args).map (·,loc)) := by rfl
  rw [no] at h'
  rw [readSlice,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h']
  rfl

def view (a : Sextic) :=
  (Code.evaluate (Code.plain fun _ _ => none) Code.fieldView 1 [ext (row a)]).map unpackRow

theorem view_eq (a : Sextic) : view a = some a := by
  change some (unpackRow (row a)) = _
  rw [Dot.read_row]

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

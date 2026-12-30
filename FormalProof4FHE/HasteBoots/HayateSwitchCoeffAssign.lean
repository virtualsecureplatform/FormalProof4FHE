module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffLoop
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFieldAssign

@[expose] public section
/-! Read back the borrowed first operand after the assignment has
returned. This includes the multiplication overload whose second
argument is a single Goldilocks element. -/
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

def operations (id : ℕ) (xs : List V) :=
  match id with
  | 142 => sum false xs
  | 167 => sum true xs
  | 164 => scale xs
  | _ => none

def write (p : Body) (a b : V) : Option V :=
  (Code.mutate (Code.plain operations) p 1 [Code.borrow p,b] a ()).map (·.2.1)

def assignBody (minus : Bool) := if minus then Code.fieldSubAssign else Code.fieldAddAssign

theorem write_sum (minus : Bool) (a b : Sextic) :
    write (assignBody minus) (ext (row a)) (ext (row b)) =
      some (ext (row (mergeRow minus a b))) := by
  let p := assignBody minus
  let vm := Code.plain operations
  let xs := Code.external p [Code.borrow p,ext (row b)] (ext (row a))
  let m := Code.before vm p 0 xs ()
  have h : Code.invoke vm p 1 xs () = Code.resume 3 2
      ((sum minus (both a b)).map (·,m)) := by cases minus <;> rfl
  rw [sum_run] at h
  rw [write,Code.mutate,h]
  cases minus <;> rfl

theorem write_scale (a : Sextic) (x : GoldWord) :
    write Code.fieldScaleAssign (ext (row a)) (gold x.val) =
      some (ext (row (Packed.Mixed.scaled a x))) := by
  let p := Code.fieldScaleAssign
  let vm := Code.plain operations
  let xs := Code.external p [Code.borrow p,gold x.val] (ext (row a))
  let m := Code.before vm p 0 xs ()
  have h : Code.invoke vm p 1 xs () = Code.resume 3 2
      ((scale [ext (row a),gold x.val]).map (·,m)) := by rfl
  rw [scale_run] at h
  rw [write,Code.mutate,h]
  rfl

theorem write_sum_value (minus : Bool) (a b : Sextic) :
    (write (assignBody minus) (ext (row a)) (ext (row b))).map result =
      some (if minus then value a - value b else value a + value b) := by
  rw [write_sum,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,merge_value]

theorem write_scale_value (a : Sextic) (x : GoldWord) :
    (write Code.fieldScaleAssign (ext (row a)) (gold x.val)).map result =
      some (value a * algebraMap Goldilocks K (goldValue x)) := by
  rw [write_scale,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,Packed.Mixed.scaled_value]
  rfl

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

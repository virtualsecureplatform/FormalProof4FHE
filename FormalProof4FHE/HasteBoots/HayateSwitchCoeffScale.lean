module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFieldScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchWideSpecial
public import FormalProof4FHE.HasteBoots.HayateSwitchMixedInvariant

@[expose] public section
/-! Execute extension multiplication by a base element. The map
callback takes one word by value, with the multiplier borrowed from
its capture. Keep the unreduced inputs until the base multiply. -/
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

def readWord (v : V) : GoldWord :=
  match v.field 0 with
  | .word x => trunc x
  | _ => 0

theorem read_word (x : GoldWord) : readWord (gold x.val) = x := by
  change trunc x.val = _
  exact Fin.ext (Nat.mod_eq_of_lt x.isLt)

theorem part (a : Sextic) (d : Fin 6) : (row a).part d.val = gold (a d).val := by
  fin_cases d <;> rfl

def mulCall (op : Words.Ops) (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 206,[a,x] => some (gold (op.binary .times (readWord a) (readWord x)).val)
  | _,_ => none

def visit (f a : V) :=
  Code.evaluate (Code.plain (mulCall Words.source)) Code.fieldScaleLane 2 [f,.pair a .empty]

def mapCall (id : ℕ) (xs : List V) : Option V :=
  match id,xs with
  | 283,[a,f] => collect (fun d => visit (ext (f.field 0)) (a.part d.val))
  | _,_ => none

def scale (xs : List V) := Code.evaluate (Code.plain mapCall) Code.fieldScale 2 xs

theorem visit_run (a x : GoldWord) :
    visit (ext (gold x.val)) (gold a.val) = some (gold (mul a x).val) := by
  rw [visit,Words.source_eq]
  change some (gold (mul (readWord (gold a.val)) (readWord (gold x.val))).val) = _
  rw [read_word,read_word]

theorem map_run (a : Sextic) (x : GoldWord) :
    collect (fun d : Fin 6 => visit (ext (gold x.val)) ((row a).part d.val)) =
      some (row (Packed.Mixed.scaled a x)) := by
  simp only [part,visit_run]
  exact collect_eq _

theorem scale_run (a : Sextic) (x : GoldWord) :
    scale [ext (row a),gold x.val] = some (ext (row (Packed.Mixed.scaled a x))) := by
  let vm := Code.plain mapCall
  let xs := [ext (row a),gold x.val]
  let m := Code.before vm Code.fieldScale 0 xs ()
  have h : Code.invoke vm Code.fieldScale 1 xs () = Code.resume 3 2
      ((collect (fun d : Fin 6 => visit (ext (gold x.val)) ((row a).part d.val))).map (·,m)) := by
    rfl
  rw [map_run] at h
  rw [scale,Code.evaluate,Code.eval,Code.invoke_add _ _ 1 1,h]
  change some (Cell.data 0 _) = some (Cell.data 0 _)
  congr 2
  funext k
  cases k <;> rfl

theorem scale_value (a : Sextic) (x : GoldWord) :
    (scale [ext (row a),gold x.val]).map result =
      some (value a * algebraMap Goldilocks K (goldValue x)) := by
  rw [scale_run,Option.map_some]
  change some (value (unpackRow (row _))) = _
  rw [Dot.read_row,Packed.Mixed.scaled_value]
  rfl

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffScale
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeFieldAdd

@[expose] public section
/-! The two coefficientwise loops differ only in the base-field
assignment invoked at the mutable subscript. Run both with the
subpointer chosen by the generated instruction. -/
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

def combine (minus : Bool) (x y : GoldWord) :=
  if minus then sub x y else add x y

def mergeRow (minus : Bool) (a b : Sextic) : Sextic := fun j => combine minus (a j) (b j)

theorem merge_value (minus : Bool) (a b : Sextic) :
    value (mergeRow minus a b) = if minus then value a - value b else value a + value b := by
  apply HayateGoldSix.basis.equivFun.injective
  cases minus <;> simp only [Bool.false_eq_true,ite_true,ite_false,value,map_add,map_sub,
    LinearEquiv.apply_symm_apply] <;> funext d
  · exact add_value (a d) (b d)
  · exact sub_value (a d) (b d)

def assigned (minus : Bool) :=
  Words.source.write (if minus then .minus else .plus)

theorem assigned_eq (minus : Bool) : assigned minus = combine minus := by
  rw [assigned,Words.source_eq]
  cases minus <;> rfl

def update (minus : Bool) (v : V) (i : ℕ) (y : V) :=
  v.replace [i] (gold (assigned minus (readWord (v.part i)) (readWord y)).val)

theorem update_eq (minus : Bool) (a : Sextic) (d : Fin 6) (y : GoldWord) :
    update minus (row a) d.val (gold y.val) =
      row (Function.update a d (combine minus (a d) y)) := by
  rw [update,assigned_eq,part,read_word,read_word]
  simp only [row,Cell.replace,ite_eq_left d.isLt]
  congr 1
  funext j
  by_cases h : j = d.val
  · subst j
    simp [d.isLt]
  · rw [ite_eq_right h]
    split
    · rename_i e
      rw [Function.update_of_ne (show (⟨j,e⟩ : Fin 6) ≠ d from fun eq => h (congrArg Fin.val eq))]
    · rfl

def arith (id : ℕ) (xs : List V) (m : Locals Unit Unit) : Reply Unit Unit :=
  match id,xs with
  | 209,[.subptr k [i],y] => some (.empty,m.write k (update false (m.slots k) i y))
  | 285,[.subptr k [i],y] => some (.empty,m.write k (update true (m.slots k) i y))
  | _,_ => none

def vm : Machine Unit Unit := ⟨Code.sexticGlobal,arith⟩
def body (minus : Bool) := if minus then Code.fieldSub else Code.fieldAdd
def sum (minus : Bool) (xs : List V) := Code.evaluate vm (body minus) (1+32) xs
def atLane (a b : Sextic) (i : ℕ) : Entry Unit Unit :=
  ⟨1,[(2,ext (row b)),(3,row a),(4,.word i)],()⟩

variable (minus : Bool) (a b : Sextic) (d : Fin 6)

theorem enter : (atLane a b 0).has (Code.invoke vm (body minus) 1 (both a b) ()) := by
  cases minus <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lane : Path vm (body minus) (atLane a b d.val) 5
    (atLane (Function.update a d (combine minus (a d) (b d))) b (d.val+1)) := by
  intro bank
  let e := atLane a b d.val
  let m := e.before vm (body minus) bank 3
  have h : vm.run (body minus) (e.start bank) 4 = Code.resume 7 9
      (some (.empty,m.write 3 (update minus (row a) d.val (gold (b d).val)))) := by
    cases minus <;> fin_cases d <;> rfl
  rw [update_eq] at h
  rw [show 5 = 4+1 from rfl,Machine.run_add,h]
  cases minus <;> fin_cases d <;> exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

end Coeff

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchWideProduct
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeWideProduct

@[expose] public section
/-! Both binomial extension multiplication entry points. Specialization
always returns Some, so no assumption on the generic fallback is
needed. The assignment proof observes the mutated caller slot. -/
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

def ext (x : V) : V := .data 0 fun i => if i = 0 then x else .empty

def arrayMul (id : ℕ) (xs : List V) : Option V :=
  if id = 317 then Code.evaluate (Code.plain calls) Code.goldProduct 60 xs else none

def special (id : ℕ) (xs : List V) : Option V :=
  if id = 199 then Code.evaluate (Code.plain arrayMul) Code.specializedMultiply 2 xs else none

def extension (id : ℕ) (xs : List V) : Option V :=
  if id = 80 then Code.evaluate (Code.plain special) Code.extensionMultiply 3 xs else none

def assign (a b : Sextic) : Option V :=
  (Code.mutate (Code.plain extension) Code.assignMultiply 1
    [Code.borrow Code.assignMultiply,ext (row b)] (ext (row a)) ()).map (·.2.1)

def both (a b : Sextic) := [ext (row a),ext (row b)]

theorem special_run (a b : Sextic) (c : V) (h : product a b = some c) :
    ∃ y, special 199 [row a,row b] = some (.data 1 y) ∧ y 0 = c := by
  let vm := Code.plain arrayMul
  let m := Code.before vm Code.specializedMultiply 0 [row a,row b] ()
  have first : Code.invoke vm Code.specializedMultiply 1 [row a,row b] () =
      Code.resume 3 2 ((product a b).map (·,m)) := by rfl
  rw [h] at first
  change ∃ y, (Code.eval vm Code.specializedMultiply 2 [row a,row b] ()).map Prod.fst =
    some (.data 1 y) ∧ y 0 = c
  rw [Code.eval,Code.invoke_add _ _ 1 1,first]
  exact ⟨_,rfl,rfl⟩

theorem extension_run (a b : Sextic) :
    ∃ r, extension 80 (both a b) = some r ∧ unpackRow (r.field 0) = multiply a b := by
  obtain ⟨c,h,hc⟩ := product_run a b
  obtain ⟨y,hy,e⟩ := special_run a b c h
  let vm := Code.plain special
  let m := Code.before vm Code.extensionMultiply 0 (both a b) ()
  have first : Code.invoke vm Code.extensionMultiply 1 (both a b) () =
      Code.resume 5 2 ((special 199 [row a,row b]).map (·,m)) := by rfl
  rw [hy] at first
  change ∃ r, (Code.eval vm Code.extensionMultiply 3 (both a b) ()).map Prod.fst =
    some r ∧ _
  rw [Code.eval,Code.invoke_add _ _ 1 2,first]
  exact ⟨_,rfl,show unpackRow (y 0) = _ from e ▸ hc⟩

theorem assign_run (a b : Sextic) :
    ∃ r, assign a b = some r ∧ unpackRow (r.field 0) = multiply a b := by
  obtain ⟨r,h,hr⟩ := extension_run a b
  let vm := Code.plain extension
  let xs := Code.external Code.assignMultiply [Code.borrow Code.assignMultiply,ext (row b)]
    (ext (row a))
  let m := Code.before vm Code.assignMultiply 0 xs ()
  have first : Code.invoke vm Code.assignMultiply 1 xs () =
      Code.resume 3 2 ((extension 80 (both a b)).map (·,m)) := by rfl
  rw [h] at first
  refine ⟨r,?_,hr⟩
  rw [assign,Code.mutate,first]
  rfl

def result (x : V) := value (unpackRow (x.field 0))

/-- Values are unchanged by the choice of input representatives. -/
theorem value_eq (a b : Sextic) :
    (extension 80 (both a b)).map result = some (value a * value b) ∧
    (assign a b).map result = some (value a * value b) := by
  obtain ⟨x,hx,ex⟩ := extension_run a b
  obtain ⟨y,hy,ey⟩ := assign_run a b
  rw [hx,hy,Option.map_some,Option.map_some,result,result,ex,ey,multiply_value]
  exact ⟨rfl,rfl⟩

def times (x y : K) : K :=
  ((extension 80 (both (sextic x) (sextic y))).map result).getD 0

def timesAssign (x y : K) : K :=
  ((assign (sextic x) (sextic y)).map result).getD 0

theorem times_eq : times = fun x y => x*y := by
  funext x y
  rw [times,(value_eq _ _).1,value_sextic,value_sextic]
  rfl

theorem timesAssign_eq : timesAssign = fun x y => x*y := by
  funext x y
  rw [timesAssign,(value_eq _ _).2,value_sextic,value_sextic]
  rfl

end Arithmetic

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

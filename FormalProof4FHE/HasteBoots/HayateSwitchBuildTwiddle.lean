module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildArray
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildReverse

@[expose] public section
/-! Execute the second root search in init_negacyclic_twiddles.
The two mutable slices are disjoint projections of the caller slot. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

namespace Twiddle
open ConcreteNTTInitializedRootConstruction (construct)
open ConcreteNTTInitializedSearch (word)
open ConcreteNTTTwiddleIndices (forward inverse)
open ConcreteNTTTwiddleArray (inverseValue)
open ConcreteNTTDiv64Initialization (mulMod)

def ops : Action
  | 902,[x] => build x
  | 934,[d,k] => Root.find d k
  | 434,[.data 1 f] => some (f 0)
  | 917,[.word n] => some (.word (count n))
  | 935,[d,x] => reverse d x
  | 762,[.word x,.word y] => some (.word ((x+radix-y)%radix))
  | 733,[x,d] => rem x d
  | _,_ => none

def vm := Code.plain ops
def p := Code.primeInit
def ptr (i : ℕ) : V := .subptr p.locals.length [i]
def args (q n : V) : List V := [q,n,ptr 0,ptr 1]
def both (a b : Array Limb) : V := .pair (array a) (array b)

structure Context where
  d : ℕ
  w : Limb

namespace Context
variable (c : Context)

def row (i : ℕ) (wk : Limb) (v : V) (pc : ℕ) (extra : Live Unit := []) : Frame :=
  ⟨pc,extra ++ [(1,modulus),(2,.word (2^c.d)),(3,ptr 0),(4,ptr 1),(5,divisor gold),
    (7,limb c.w),(13,.word i),(14,limb wk),(15,.word c.d),(p.locals.length,v)],()⟩

structure Valid : Prop where
  lo : 0 < c.d
  hi : c.d+1 < 64

theorem fits (h : c.Valid) : 2^c.d < radix :=
  Nat.pow_lt_pow_right (by decide) (Nat.lt_of_succ_lt h.hi)

end Context

attribute [local irreducible] build Root.find

theorem degree (d : ℕ) (hi : d+1 < 64) : (2*2^d)%2^64 = 2^(d+1) := by
  rw [Nat.mul_comm,← pow_succ,Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi)]

theorem enter (d x : ℕ) (hi : d+1 < 64) (root : construct gold d = .root x)
    (hx : x < radix) (v : V) :
    (Context.row ⟨d,word x⟩ 0 1 v 9).has
      (Code.invoke vm p 5 (Code.external p (args modulus (.word (2^d))) v) ()) := by
  let xs := Code.external p (args modulus (.word (2^d))) v
  let m0 := Code.args xs ()
  let u0 := (Entry.mk 0 [] ()).before vm p m0.slots 0
  let m1 := u0.write 5 (divisor gold)
  have h1 : Code.invoke vm p 1 xs () = .atBlock 2 m1 := by
    change Code.resume 5 2 ((build modulus).map (·,u0)) = _
    rw [initialized]
    rfl
  let u1 := (Entry.mk 2 [] ()).before vm p m1.slots 0
  let m2 := u1.write 8 (.present (.word x))
  have h2 : Code.invoke vm p 2 xs () = .atBlock 4 m2 := by
    rw [Code.invoke_add _ _ 1 1,h1]
    change Code.resume 8 4 ((Root.find (divisor gold) (.word ((2*2^d)%2^64))).map (·,u1)) = _
    rw [degree d hi,Root.find_eq d hi,root]
    rfl
  let u := (Entry.mk 4 [] ()).before vm p m2.slots 1
  have h3 : Code.invoke vm p 4 xs () = .atBlock 8 (u.write 15 (.word d)) := by
    rw [Code.invoke_add _ _ 2 2,h2]
    change Progress.atBlock 8 (u.write 15 (.word (count (2^d)))) = _
    rw [count_pow _ (by omega)]
  rw [Code.invoke_add _ _ 4 1,h3]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,trivial⟩
  exact (word_eq x hx).symm

end Twiddle

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

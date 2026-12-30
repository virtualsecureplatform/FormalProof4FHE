module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifCell
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeDifPowers

@[expose] public section
/-! The fallback builds one power table. The multiplication callback
is the concrete WHIR closure. Its result and every stored word are
determined by the input root. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open Finset

namespace Dif
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open ConcreteNTTBitReverse (word)
open HayateKeyTransform (low highPart dif evaluation)
open WhirBooleanRows (join)

namespace Powers

variable (w : F)


def body := resolve Code.difPowers

def engine (op : Ops) : Machine Data Unit :=
  ⟨globals,fun id args m =>
    match id,args with
    | 538,[.word _] => some (.vector 0 (fun _ => .empty),m)
    | 99,[.vector n _] => some (.word n,m)
    | 539,[.ptr p,x] => push m p x
    | 536,[cap,v] => (Code.evaluate (Code.plain op) Code.twiddleMul 2 [cap,v]).map (·,m)
    | _,_ => none⟩

abbrev vm := engine fields

def contents (n : ℕ) (i : ℕ) : V := if i < n then base (w^i) else .empty

def partialVec (n : ℕ) : V := .vector n (contents w n)

theorem empty : contents w 0 = fun _ => .empty := by
  funext j
  simp [contents]

theorem cons (n : ℕ) :
    (fun i => if i = n then base (w^n) else contents w n i) = contents w (n+1) := by
  funext i
  by_cases h : i = n
  · simp [h,contents]
  · simp [contents,h,show i < n+1 ↔ i < n by omega]

variable (count : ℕ)

def state (i : ℕ) : Frame Unit :=
  ⟨3,[(1,.word count),(2,base w),(4,.absent),(5,partialVec w i),(7,base (w^i))],()⟩

def args : List V := [.word count,base w,base 1,.absent]

theorem start : (state w count 0).has (Code.invoke vm body 2 (args w count) ()) := by
  rw [state,partialVec,empty,pow_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def writing (i : ℕ) : Frame Unit :=
  ⟨8,(state w count i).live,()⟩

theorem write (i : ℕ) :
    Code.Path vm body (writing w count i) 3 (state w count (i+1)) := by
  intro b
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_,trivial⟩
  · change Cell.vector (i+1) (fun j => if j = i then base (w^i) else contents w i j) =
      partialVec w (i+1)
    rw [cons]; rfl
  · change base (w^i * w) = base (w^(i+1))
    rw [pow_succ]

theorem step (i : ℕ) (lt : i < count) :
    Code.Path vm body (state w count i) 5 (state w count (i+1)) := by
  refine Code.Path.trans (n := 2) ?_ (write w count i)
  intro b
  let e := state w count i
  let m := e.before vm body b 1
  change Code.Entry.has _ (.atBlock (if decide (i < count) then 8 else 9) m)
  rw [decide_eq_true lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem path (i : ℕ) (hi : i ≤ count) :
    Code.Path vm body (state w count 0) (i*5) (state w count i) := by
  induction i with
  | zero => intro b; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ i ih =>
    rw [Nat.succ_mul]
    exact (ih (by omega)).trans (step w count i hi)

def compute := Code.evaluate (engine sourceFields) body (2+(count*5+3)) (args w count)

theorem compute_eq : compute w count = some (partialVec w count) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (start w count)
  obtain ⟨c,u⟩ := Code.Entry.restart (path w count count le_rfl b)
  rw [compute,sourceFields_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 2 _ _ _,h,Machine.run_add,u]
  let e := state w count count
  let m := e.before vm body c 1
  have done : vm.run body (e.start c) 2 =
      Progress.atBlock (if decide (count < count) then 8 else 9) m := rfl
  rw [show (3 : ℕ) = 2+1 from rfl,Machine.run_add,done,decide_eq_false (lt_irrefl count)]
  rfl

abbrev Make := F → ℕ → Option V

def preVM (op : Ops) (make : Make) := Code.plain (X := Data) fun
  | 520,[.word n,.custom (.base u),.custom (.base x),.data 0 _] =>
      if x = 1 then make u n else none
  | id,xs => op id xs

def pre (make : Make) (n : ℕ) :=
  Code.evaluate (preVM sourceFields make) Code.difTwiddles 3 [.word n,base w]

theorem pre_eq (make : Make) (n : ℕ) :
    pre w make n = make w (n/2) := by
  let vm' := preVM fields make
  let xs := [.word n,base w]
  let m := Code.before vm' Code.difTwiddles 1 xs ()
  have start : Code.invoke vm' Code.difTwiddles 2 xs () =
      Code.resume 0 4 ((if (1 : F) = 1 then make w (n >>> 1) else none).map (·,m)) := rfl
  rw [pre,sourceFields_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 2 1,start,ite_eq_left rfl,
    Nat.shiftRight_eq_div_pow,pow_one]
  cases make w (n/2) <;> rfl

theorem twiddles (n : ℕ) :
    pre w compute n = some (partialVec w (n/2)) := by
  rw [pre_eq,compute_eq]

end Powers

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

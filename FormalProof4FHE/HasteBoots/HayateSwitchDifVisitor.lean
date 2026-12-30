module
public import FormalProof4FHE.HasteBoots.HayateSwitchDifChunkRun

@[expose] public section
/-! Execute visit_dif_stages. Halving the current length, doubling
the stride and advancing one stage preserve their product and square
the effective root. -/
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
open Buffers

namespace Sweep

namespace Visitor

variable (v : Row)


attribute [local irreducible] visit

def body := resolve Code.difVisit

def vm : Machine Data Row :=
  ⟨globals,fun id xs m => do
    let (519,[cap,args]) := (id,xs) | none
    let .word n := args.field 0 | none
    let .word h := args.field 1 | none
    let .word s := args.field 2 | none
    let (x,u) ← visit cap n h s m.state
    some (x,{m with state := u})⟩

def env (w : F) := capture 32 (slice 0 32) (Powers.partialVec w 16) .absent

def state (w : F) (n s : ℕ) (v : Row) (pc : ℕ := 1) : Frame Row :=
  ⟨pc,[(1,.word n),(2,env w),(3,.word s)],v⟩

abbrev Path := Code.Path vm body

variable (q : Stage)

theorem positive :
    Path (state q.w (q.h+q.h) q.s v) 1 (state q.w (q.h+q.h) q.s v 2) := by
  intro b
  let m := (state q.w (q.h+q.h) q.s v).before vm body b 0
  change Code.Entry.has _ (.atBlock (if decide (q.h+q.h ≥ 2) then 2 else 3) m)
  have h := q.bounds
  rw [decide_eq_true (show q.h+q.h ≥ 2 by omega)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

def advanced := Code.Entry.mk (X := Data) 7
  [(2,env q.w),(3,.word q.s),(6,.word q.h)] (q.next v q.s)

theorem dispatch :
    Path (state q.w (q.h+q.h) q.s v 2) 2 (advanced v q) := by
  intro b
  let e := state q.w (q.h+q.h) q.s v 2
  let m := e.before vm body b 1
  have half : (q.h+q.h)/2 = q.h := by omega
  change Code.Entry.has _ (Code.resume 9 7 (show Option (V × Locals Data Row) from do
    let (x,u) ← visit q.env (q.h+q.h) ((q.h+q.h)/2) q.s v
    some (x,{m with state := u})))
  rw [half,q.visit_eq]
  refine ⟨rfl,rfl,rfl,rfl,?_,trivial⟩
  exact congrArg Cell.word half

theorem step :
    Path (state q.w (q.h+q.h) q.s v) 4 (state q.w q.h (q.s*2) (q.next v q.s)) := by
  refine ((positive v q).trans (dispatch v q)).trans (k := 1) ?_
  intro b
  refine ⟨rfl,rfl,rfl,rfl,?_,trivial⟩
  change Cell.word (X := Data) ((q.s+q.s) % 2^64) = .word (q.s*2)
  have h := q.bounds
  rw [Nat.mod_eq_of_lt (by omega),Nat.mul_two]

theorem all (w : F) (d s : ℕ) (fit : 2^d*s = 32) :
    Code.Total vm body (state w (2^d) s v) (d*4+2)
      (fun x z => x = .absent ∧ Complete d s (w^s) v z) := by
  induction d generalizing s v with
  | zero =>
    exact Code.Total.returned (v := .absent) (s := v) (fun _ => rfl)
      ⟨rfl,Complete.zero _ _ _⟩
  | succ d ih =>
    have half : 2^d*s = 16 := by rw [pow_succ',mul_assoc] at fit; omega
    let st : Stage := ⟨2^d,s,w,half⟩
    let next := st.next v s
    have h : 2^d*(s*2) = 32 := by rw [← mul_assoc,half]; decide
    have nextStages := ih next (s*2) h
    rw [pow_mul] at nextStages
    have go := step v st
    rw [show 2^(d+1) = st.h+st.h by rw [pow_succ,Nat.mul_two]]
    intro b
    rw [show (d+1)*4+2 = 4+(d*4+2) by omega,Machine.run_add]
    obtain ⟨x,z,e,hx,tail⟩ := nextStages.use (go b)
    exact ⟨x,z,e,hx,tail.peel (pass_done d s (w^s) v)⟩

def run (n : ℕ) (cap : V) (v : Row) :=
  Code.eval vm body (1+(n.log2*4+2)) [.word n,cap] v

theorem run_eq (w : F) :
    ∃ z, run 32 (env w) v = some (.absent,z) ∧ Same 32 z (dif 5 w v) := by
  have h := all v w 5 1 (by decide)
  have first : (state w (2^5) 1 v).has
      (Code.invoke vm body 1 [.word 32,env w] v) := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  obtain ⟨x,z,run',rfl,done⟩ := h.use first
  refine ⟨z,?_,?_⟩
  · apply Code.eval_iff.mpr
    rw [Code.invoke_add _ _ 1]
    exact run'
  · rw [pow_one] at done
    exact done.one

end Visitor

end Sweep

end Dif

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceShortCircuit
public import FormalProof4FHE.HasteBoots.HayateDelayed

@[expose] public section
/-! Translate the digit loop and virtual borrow test on the public Goldilocks profiles. No column counts or successful Boolean tests are supplied by the prover. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls HayateRustFlow HayateRustRun HayateRustChain
open HayateRustEntry HayateRustAccepted
open HayateRustDeferred (path)
open HayateRustRoles (singleGate handoffId keyId keySlot mainSlot)
open HayateRustVerifiers (role params setup packet gates opening comparisons head beforeOpening
  finish offset configId countId compareId checkId openId program Present from_path)

set_option maxHeartbeats 3600000
set_option maxRecDepth 30000

variable {α S : Type} {m : Model α} {fx : Effects α S} {a : Call α} {r : Local α}
    {t : List (Event (Call α))} {b : Bool} {k : Entry} {s : Surface} {x y z : S}

open HayateRustChecks (digits special borrowCount)
open HayateRustDirect (decomp keyDigits)
open HayateRustSchedule (Digits)

namespace Columns
def bits (b : Bool) := if b then 8 else 5
def number (b : Bool) := if b then 8 else 13
def later (b : Bool) := if b then 2 else 12
def plan (b : Bool) := if b then HayateDelayed.rotation else HayateDelayed.switching
def top := 18446744069414584320

/-- Each successful division by a nontrivial radix strictly decreases the top. -/
def loop (radix top : ℕ) :=
  if h : 1 < radix ∧ top ≠ 0 then loop radix (top / radix) + 1 else 0
termination_by top
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h.2) h.1

def accepts (digits actual : ℕ) (oneBit paired : Bool) : Prop :=
  let single := if oneBit then 1 else digits - 1
  if paired then single ≤ actual ∧ actual - single = single else actual = single

theorem counted_digits (b : Bool) : loop (2 ^ bits b) top = number b := by
  cases b <;> decide +kernel

theorem checked_length {n : ℕ} (h : accepts (number b) n b b) : n = later b := by
  cases b <;> simp [accepts,number,later] at * <;> omega

/-- Local return semantics for the configuration getters, key column iterator and length tests.
The radix predicate only needs to be interpreted after successful configuration validation. -/
structure Methods (m : Model α) : Prop where
  basis : ∀ b cfg out, Applied m (decomp b) cfg out → out.get 0 = cfg.get 2
  keys : ∀ c, m.primitive keyColumns c → c.out.len = (c.arg 1).len
  digit : ∀ b cfg out, cfg.get 0 = .word (bits b) → Applied m digits cfg out →
    out = .word (loop (2 ^ (cfg.get 0).num) top)
  key : ∀ cfg out, cfg.get 2 = .word (bits false) → Applied m keyDigits cfg out →
    out = .word (loop (2 ^ (cfg.get 2).num) top)
  radix : ∀ b cfg d flag, cfg.get 0 = .word (bits b) →
    Applied m digits cfg d → Applied m special cfg flag →
    flag = .flag (2 ^ (cfg.get 0).num == (256 : ℕ) && d.num == 8)
  count : ∀ c d n u v, m.primitive borrowCount c → c.arg 0 = .word d →
    c.arg 1 = .flag u → c.arg 2 = .flag v → c.arg 3 = .word n →
    c.out.tag = 1 → accepts d n u v

structure Public (b : Bool) (setup : Value α) : Prop where
  ring : (setup.get 0).get 0 = .word 1024
  lwe : (setup.get 0).get 1 = .word 728
  basis : (setup.get 0).get 2 = .word (bits b)
  roots : ((if b then setup.get 1 else setup).get (if b then 0 else 2)).len = (plan b).keys

variable {cfg setup out proof : Value α} (src : Methods m)
include src

theorem digit_result (h : (cfg.get 0) = .word (bits b))
    (get : Applied m digits cfg out) : out = .word (number b) := by
  rw [src.digit b _ _ h get,h,Value.num,counted_digits]

theorem count_result (bound : Public b setup) (h : Digits m b (setup.get 0) out) :
    out = .word (number b) := by
  cases b
  · rw [src.key _ _ bound.basis h,bound.basis,Value.num,counted_digits]
  obtain ⟨d,constructed,read⟩ := h
  exact digit_result src ((src.basis true _ _ constructed).trans bound.basis) read

theorem borrow_length (bound : Public b setup) (new : Applied m (decomp b) (setup.get 0) cfg)
    (good : Counted m b cfg proof) : (proof.get 0).len = later b := by
  obtain ⟨c,call,d,q,pair,actual,result⟩ := good
  have base := (src.basis b _ _ new).trans bound.basis
  have num := digit_result src base d
  have special := src.radix b _ _ _ base d q
  rw [base,num] at special
  have flag : c.arg 1 = .flag b := by cases b <;> exact special
  exact checked_length (src.count _ _ _ _ _ call num flag pair actual result)

end Columns

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

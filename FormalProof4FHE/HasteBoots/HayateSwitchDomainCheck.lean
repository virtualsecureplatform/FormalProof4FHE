module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainRoots
public import FormalProof4FHE.HasteBoots.HayateSwitchDomainSquare

@[expose] public section
/-! The extracted root check accepts the native candidate and returns precisely the design root for each stage. -/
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
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Domains
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open Material (V Data ok)
variable (i : Fin 6) (cap test : V)

abbrev Squarer := Goldilocks → ℕ → V → Option V

variable (op : Squarer)

def rootCall (f : FieldCall) : ℕ → List V → Option V
  | 176,[.custom (.base x),.word n,c] => op x n c
  | 172,[op,v] => Code.evaluate (Code.plain f) Code.minusFn 4 [op,v]
  | _,_ => none

abbrev checkVM := Code.plain (rootCall op fieldCall)
def checkBody := specialize 172 Code.checkedRoot

def input (x : Goldilocks) (n : ℕ) (a b : V) : List V := [Material.base x,.word n,a,b]

def checkedWith (x : Goldilocks) (n : ℕ) (a b : V) : Option Goldilocks := do
  let .data 1 f ← Code.evaluate (Code.plain (rootCall op sourceFields)) checkBody 9 (input x n a b) | none
  let .custom (.base z) := f 0 | none
  pure z

def entering : Material.Frame :=
  ⟨5,[(1,Material.base (candidate i)),(2,.word (bits i)),(3,cap),(4,test),(7,.word 1)],()⟩

theorem begin_check :
    (entering i cap test).has (Code.invoke (checkVM op) checkBody 3
      (input (candidate i) (bits i) cap test) ()) := by
  fin_cases i <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def half : Material.Frame :=
  ⟨7,[(2,.word (bits i)),(3,cap),(4,test),(11,Material.base (liveRoots i))],()⟩

variable (hsq : ∀ (x : Goldilocks) (n : ℕ) (v : V), n ≤ 2^64 →
  op x n v = some (Material.base (x^(2^n : ℕ))))

include hsq

theorem first_square :
    Code.Path (checkVM op) checkBody (entering i cap test) 1 (half i cap test) := by
  intro b
  let e := entering i cap test
  let m := e.before (checkVM op) checkBody b 0
  have step : (checkVM op).run checkBody (e.start b) 1 =
      Code.resume 11 7 ((op (candidate i) 1 (m.slots 14)).map (·,m)) := rfl
  have eq : op (candidate i) 1 (m.slots 14) = some (Material.base (liveRoots i)) := by
    rw [hsq _ _ _ (by decide),pow_one,squared]
  rw [step,eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def tested : Material.Frame :=
  ⟨9,[(4,test),(11,Material.base (liveRoots i)),(15,Material.base (-1))],()⟩

theorem order_check :
    Code.Path (checkVM op) checkBody (half i cap test) 1 (tested i test) := by
  intro b
  let e := half i cap test
  let m := e.before (checkVM op) checkBody b 0
  have eq : (bits i + 2^64 - 1) % 2^64 = halfBits i := by
    have := sizes i
    omega
  have step : (checkVM op).run checkBody (e.start b) 1 =
      Code.resume 15 9 ((op (liveRoots i) ((bits i+2^64-1) % 2^64) (m.slots 19)).map (·,m)) := rfl
  have fit : halfBits i ≤ 2^64 := by have := sizes i; omega
  rw [step,eq,hsq _ _ _ fit,liveHalf]
  exact ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkedWith_eq :
    checkedWith op (candidate i) (bits i) cap test = some (liveRoots i) := by
  obtain ⟨b,h⟩ := Code.Entry.restart (begin_check i cap test op)
  obtain ⟨c,r⟩ := Code.Entry.restart
    (((first_square i cap test op hsq).trans (order_check i cap test op hsq)) b)
  rw [checkedWith,sourceFields_eq,Code.evaluate,Code.eval,Code.invoke_add _ _ 3 6,h,
    show 6 = (1+1)+4 by rfl,Machine.run_add,r]
  rfl


omit hsq

def checked := checkedWith squares

theorem checked_eq : checked (candidate i) (bits i) cap test = some (liveRoots i) :=
  checkedWith_eq i cap test squares squares_eq

end Domains

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandCalls

@[expose] public section
/-! Execution of the inner loop through the multiplication and
the checked mutable index for the upper half of the vector. -/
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

namespace Expansion
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


structure Round where
  n : ℕ
  f : Fn
  z : K
  rest : V

namespace Round

variable (q : Round)

def buf (i : ℕ) := partialCells q.n q.f q.z i

def frame (pc i : ℕ) (data : ℕ → V) (xs : Live K := []) : Entry :=
  ⟨pc,[(2,.vector (q.n*2) data),(8,q.rest),(13,.custom q.z),(14,.word q.n),
    (24,.iter q.n Cell.word i)] ++ xs,()⟩

def loop (i : ℕ) := q.frame 20 i (q.buf i)

def next (i : ℕ) (item : V) := q.frame 21 i (q.buf (i-1)) [(25,item)]

def read (i : ℕ) := q.frame 24 (i+1) (q.buf i)
  [(29,.word i),(32,.custom (q.f i))]

def prod (i : ℕ) := q.f i * q.z

def high (i : ℕ) := q.frame 26 (i+1) (q.buf i)
  [(29,.word i),(30,.custom (q.prod i)),(36,.custom (q.prod i)),(37,.subptr 2 [i+q.n])]

def upper (i : ℕ) := put (q.buf i) (i+q.n) (q.prod i)

def low (i : ℕ) := q.frame 27 (i+1) (q.upper i)
  [(30,.custom (q.prod i)),(44,.subptr 2 [i])]

variable {i : ℕ}

theorem more (h : i < q.n) :
    Path (q.loop i) 1 (q.next (i+1) (.present (.word i))) := by
  intro b
  let m := (q.loop i).before vm Code.equality b 0
  change Code.Entry.has _ (Code.resume 25 21
    (if i < q.n then some (.present (.word i),m.write 24 (.iter q.n Cell.word (i+1)))
     else some (.absent,m)))
  rw [ite_eq_left h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fetch (h : i < q.n) :
    Path (q.next (i+1) (.present (.word i))) 2 (q.read i) := by
  intro b
  let m := (q.next (i+1) (.present (.word i))).before vm Code.equality b 1
  change Code.Entry.has _ (Code.resume 32 24
    (if i < q.n*2 then some (q.buf i i,m) else none))
  rw [ite_eq_left (show i < q.n*2 by omega),buf,old_value _ _ i h]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem multiply (h : i < q.n) (cap : q.n*2 < 2^64) :
    Path (q.read i) 2 (q.high i) := by
  intro b
  let m := (q.read i).before vm Code.equality b 1
  let index := (i+q.n) % 2^64
  change Code.Entry.has _ (Code.resume 37 26
    (if index < q.n*2 then some (.subptr 2 [index],m) else none))
  have key : index = i+q.n := Nat.mod_eq_of_lt (by omega)
  rw [key,ite_eq_left (show i+q.n < q.n*2 by omega)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Round

end Expansion

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

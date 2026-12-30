module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideTail

@[expose] public section
/-! Execute the prefix borrow, suffix borrow and copy for the
last input block. The slice lengths agree even when the suffix
is empty. Later padding writes are outside the copied interval. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

namespace Wide

variable (k : Kernel W) (t : Tail W) (s : State W) (g : Grid W) {i : ℕ}

def slot (t : Tail W) (i : ℕ) : V W := .custom (.portion 74 i 0 t.len)

def rest (t : Tail W) (i : ℕ) := window (t.src i) t.o

def copied (t : Tail W) (g : Grid W) (i : ℕ) := patch g i 0 t.len (rest t i)

theorem destination (hi : i < 8) :
    Path (vm k) p (writing t s g i 40 [(88,.word i)]) 1
      (writing t s g i 44 [(86,slot t i)]) := by
  intro b
  let m := (writing t s g i 40 [(88,.word i)]).before (vm k) p b 0
  change (writing t s g i 44 _).has
    (Code.resume 86 44 ((region 74 (grid 8 136 g) i 0 t.len).map (·,m)))
  rw [region_eq _ g hi (Nat.zero_le t.len) t.bound.le]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem checkSource (hi : i < 8) :
    Path (vm k) p (writing t s g i 44 [(86,slot t i)]) 1
      (writing t s g i 50 [(85,slot t i),(96,.word i)]) := by
  intro b
  refine through 50 hi rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem readSuffix (hi : i < 8) :
    Path (vm k) p (writing t s g i 50 [(85,slot t i),(96,.word i)]) 1
      (writing t s g i 56 [(85,slot t i),(94,.vector t.len (rest t i))]) := by
  intro b
  let e := writing t s g i 50 [(85,slot t i),(96,.word i)]
  let m := e.before (vm k) p b 0
  have step : (vm k).run p (e.start b) 1 = Code.resume 94 56
      ((regionAt t.n (t.src i) t.o t.n).map (·,m)) := by
    dsimp only [m,e]
    interval_cases i <;> rfl
  rw [regionAt,ite_eq_left ⟨t.le,le_rfl⟩] at step
  change (writing t s g i 56 _).has ((vm k).run p (e.start b) 1)
  rw [step]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem copySuffix (hi : i < 8) :
    Path (vm k) p (writing t s g i 56 [(85,slot t i),(94,.vector t.len (rest t i))]) 1
      (writing t s (copied t g i) i 66) := by
  intro b
  let e := writing t s g i 56 [(85,slot t i),(94,.vector t.len (rest t i))]
  let m := e.before (vm k) p b 0
  change (writing t s _ i 66).has (Code.resume 84 66
    ((copy (grid 8 136 g) i 0 t.len (.vector t.len (rest t i))).map
      (fun v => (.empty,m.write 74 v))))
  rw [copy_eq g _ hi (by simpa using t.bound.le)]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem rowCopy (hi : i < 8) :
    Path (vm k) p (padding t s g i) 7 (writing t s (copied t g i) i 66) :=
  (((((selectRow k t s g hi).trans (checkRow k t s g hi)).trans
    (destination k t s g hi)).trans (checkSource k t s g hi)).trans
    (readSuffix k t s g hi)).trans (copySuffix k t s g hi)

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseRead

@[expose] public section
/-! The paired branch reads a second digest from the current level.
The unpaired branch consumes one auxiliary digest and checks its
orientation. Exhaustion immediately returns false. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


def Walk.withAux (w : Walk) (aux : List Digest) := {w with aux}

def outcome (expected : Option (List Input)) (v : V) (t : List Input) : Prop :=
  match expected with
  | none => v = Cell.flag false
  | some xs => v = Cell.flag true ∧ t = xs

theorem missing (fn : Hashing) (w : Walk) (x : Entry) :
    Total fn ((w.withAux []).holding 86 x) 6 (outcome none) := by
  exact Code.Total.returned (v := .flag false) (s := w.row.trace) (fun _ => rfl) rfl

def oriented (w : Walk) (x : Entry) (s : Digest) (pc : ℕ) :=
  w.frame pc [(71,.word x.1),(75,.custom (.hash x.2)),(105,.custom (.hash s))]

theorem auxiliary (fn : Hashing) (w : Walk) (x : Entry) (s : Digest) (ss : List Digest) :
    Path fn ((w.withAux (s::ss)).holding 86 x) 7
      (parent (w.withAux ss) x.1 (single x s).2) := by
  have take : Path fn ((w.withAux (s::ss)).holding 86 x) 4
      (oriented (w.withAux ss) x s (if decide (x.1 % 2 = 0) then 99 else 100)) :=
    fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  by_cases even : x.1 % 2 = 0
  · simp only [single,even,decide_true,↓reduceIte] at take ⊢
    exact take.trans (k := 3) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)
  · simp only [single,even,decide_false,↓reduceIte] at take ⊢
    exact take.trans (k := 3) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

def paired (w : Walk) (x y : Entry) :=
  w.frame 98 [(71,.word x.1),(99,.custom (.hash x.2)),(101,.custom (.hash y.2))]

theorem neighbor (fn : Hashing) (w : Walk) (x y : Entry)
    (read : w.row.hashes[w.i]? = some y.2) (fit : w.i + 1 < 2^64) :
    Path fn (w.holding 94 x) 3 (parent w.inc x.1 (x.2,y.2)) := by
  have first : Path fn (w.holding 94 x) 1 (paired w.inc x y) := by
    intro b
    let m := (w.holding 94 x).before (vm fn) Code.sparse b 0
    let idx := ((w.i+1) % 2^64 + 2^64 - 1) % 2^64
    have eq : idx = w.i := by unfold idx; omega
    change Code.Entry.has _ (Code.resume 101 98
      (w.row.hashes[idx]?.map fun d => (.custom (Data.hash d),m)))
    rw [eq,read]
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,trivial⟩
    exact congrArg Cell.word (Nat.mod_eq_of_lt fit)
  exact first.trans (k := 2) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem pair_found (fn : Hashing) (w : Walk) (x : Entry) (fit : x.1 < 2^32)
    (yes : x.1 % 2 = 0 ∧ w.peek = some (x.1+1)) :
    Path fn (w.holding (if decide (x.1 % 2 = 0) then 82 else 83) x) 4 (w.holding 94 x) := by
  have t := test_sibling fn w x fit
  simpa only [yes.1,yes.2,decide_true,↓reduceIte,decide_eq_true_eq] using t

theorem pair_absent (fn : Hashing) (w : Walk) (x : Entry) (fit : x.1 < 2^32)
    (no : ¬(x.1 % 2 = 0 ∧ w.peek = some (x.1+1))) :
    ∃ k ≤ 5, Path fn (w.holding (if decide (x.1 % 2 = 0) then 82 else 83) x)
      k (w.holding 86 x) := by
  by_cases ev : x.1 % 2 = 0
  · have miss : w.peek ≠ some (x.1+1) := fun h => no ⟨ev,h⟩
    have t := test_sibling fn w x fit
    simp only [ev,miss,decide_false,decide_true,↓reduceIte] at t ⊢
    exact ⟨5,le_rfl,t.trans (k := 1) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)⟩
  · simp only [ev,decide_false]
    exact ⟨1,by decide,fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseHeader

@[expose] public section
/-! Verification of the strict window order, nonzero width and
checked multiplication guards. The length test is the only remaining
branch for arbitrary submitted words at a public schedule. -/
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
variable {a : Request}


theorem guard_sorted (fn : Hashing) (ok : Shape a) : Path fn (a.pre 15) 4 (a.pre 23) := by
  have start : Path fn (a.pre 15) 2 (a.pre 19 [(22,.flag false)]) := by
    intro b
    let m := (a.pre 15).before (vm fn) Code.sparse b 1
    change Code.Entry.has _ (Code.resume 22 19 ((disorder
      (indices a.ids.length (fun i => .word (a.ids[i]?.getD 0)))).map (·,m)))
    rw [indices_eq,ordered a.ids ok.sorted]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  have endPath : Path fn (a.pre 19 [(22,.flag false)]) 2
      (a.pre (if decide (a.width = 0) then 22 else 23)) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [decide_eq_false (Nat.ne_of_gt ok.pos)] at endPath
  exact start.trans endPath

theorem guard_length (fn : Hashing) (ok : Shape a) :
    Path fn (a.pre 23) 5 (a.pre (if a.width * a.ids.length = a.xs.length then 33 else 32)) := by
  have path : Path fn (a.pre 23) 5
      (a.pre (if decide (optionNum (checked a.width a.ids.length) ≠ some a.xs.length)
        then 32 else 33)) := fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [checked,ite_eq_left ok.size] at path
  have eq : optionNum (Cell.present (.word (a.width*a.ids.length))) =
      some (a.width*a.ids.length) := rfl
  rw [eq] at path
  by_cases len : a.width * a.ids.length = a.xs.length <;> simpa [len] using path

theorem guards (fn : Hashing) (ok : Shape a) :
    Path fn (a.pre 0) 16 (a.pre (if a.width * a.ids.length = a.xs.length then 33 else 32)) :=
  ((((guard_depth fn ok).trans (guard_last fn ok)).trans (guard_max fn ok)).trans
    (guard_sorted fn ok)).trans (guard_length fn ok)

theorem bad_length (fn : Hashing) (a : Request) :
    Total fn (a.pre 32) 2 (outcome none) :=
  Code.Total.returned (v := .flag false) (s := []) (fun _ => rfl) rfl

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

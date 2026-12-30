module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashLaneFill

@[expose] public section
/-! The filled prefix grows by one and the remaining buffer count
equals the remaining job count. Every old buffer is replaced before
the array reaches the hash call. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def State.withBuf (s : State) (us : List Message) := {s with buf := us}

theorem fill_rest (api : Backend) (s : State) (prev old : List Message) (xs : List ColumnData)
    (count : old.length = xs.length) (size : ∀ x ∈ xs, x.2.length = s.w) :
    LeafPath api ((s.withBuf (prev ++ old)).fill prev.length xs) (10 * xs.length + 2)
      ((s.withBuf (prev ++ xs.map item)).frame 38) := by
  induction xs generalizing prev old with
  | nil =>
    have empty : old = [] := List.eq_nil_of_length_eq_zero count
    subst old
    exact fill_done api (s.withBuf (prev ++ [])) prev.length
  | cons x xs ih =>
    obtain _|⟨u,us⟩ := old
    · simp at count
    have path := one_lane api (s.withBuf (prev ++ u::us)) prev.length x xs
      (by simp [State.withBuf]) (size x List.mem_cons_self)
    have eq : {s.withBuf (prev ++ u::us) with
        buf := (s.withBuf (prev ++ u::us)).buf.set prev.length (item x)} =
        s.withBuf ((prev ++ [item x]) ++ us) := by
      simp [State.withBuf]
    rw [eq] at path
    have tail := ih (prev ++ [item x]) us (by simpa using count)
      (fun y hy => size y (List.mem_cons_of_mem x hy))
    rw [List.length_append,List.length_singleton] at tail
    have both := path.trans tail
    rw [List.length_cons,show 10*(xs.length+1)+2 = 10+(10*xs.length+2) by omega]
    simpa using both

theorem filled (api : Backend) (s : State) (xs : List ColumnData)
    (count : s.buf.length = xs.length) (size : ∀ x ∈ xs, x.2.length = s.w) :
    LeafPath api (s.fill 0 xs) (10 * xs.length + 2) ((s.withBuf (xs.map item)).frame 38) :=
  fill_rest api s [] s.buf xs count size

theorem hash_eight (api : Backend) (s : State) (size : s.buf.length = 8) :
    LeafPath api (s.frame 38) 6 ((s.append api s.buf).frame 16) := by
  have start : LeafPath api (s.frame 38) 3
      (({s with log := s.log ++ s.buf} : State).frame 44
        [(73,.ptr 4),(74,.custom (.hashes (s.buf.map api.hash)))]) := by
    intro b
    let m := (s.frame 38).before (vm api) Code.leaves b 2
    change Code.Entry.has _ (Code.resume 74 44
      ((Shake.execute (Shake.ofBackend api) s.buf).map fun (ds,log) =>
        (.custom (.hashes ds),{m with state := s.log ++ log})))
    rw [Shake.execute_eq,ite_eq_left size]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact start.trans (k := 3) (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩)

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

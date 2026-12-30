module
public import FormalProof4FHE.HasteBoots.HayateSwitchReaderCalls

@[expose] public section
/-! The three little-endian length forms share the same truncation
rule. In particular, wider encodings of small lengths are allowed. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Reader
open InputIndexedOracle (Byte)
open InputIndexedOracle renaming Input → Octets
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeFieldRepresentation (GoldWord)
open TranscriptFrame (fromLittleEndian)
open Wire (Sextic)
open Wire.Replay
open Source.Code (Entry Path Total)

abbrev p := Code.readerCount

def takeCount (n : ℕ) (bs : Octets) : ReplyOf ℕ :=
  if n ≤ bs.length then some (fromLittleEndian (bs.take n),bs.drop n) else none

theorem width2 (bs : Octets) :
    count (251::bs) = some (takeCount 2 bs) := by
  let input := [blob (251::bs)]
  let m := Code.before vm p 5 input ()
  have h : Code.invoke vm p 6 input () =
      Code.resume 22 20 (some (split 2 bs,m)) := rfl
  rw [count,execute,Code.evaluate,Code.eval,show 17 = 6+11 from rfl,Code.invoke_add,h,split,takeCount]
  by_cases ok : 2 ≤ bs.length
  · rw [ite_eq_left ok,ite_eq_left ok]
    let u := (m.write 22 (.present (.pair (blob (bs.take 2)) (blob (bs.drop 2))))).slots
    let e : Frame := ⟨20,[],()⟩
    let k := e.before vm p u 2
    have step : vm.run p (e.start u) 3 = Code.resume 30 39
        ((integer 2 (bs.take 2)).map (·,k)) := rfl
    have seed : Code.resume 22 20
        (some (.present (.pair (blob (bs.take 2)) (blob (bs.drop 2))),m)) = e.start u := rfl
    rw [seed,show 11 = 3+8 from rfl,Machine.run_add,step,integer,ite_eq_left (by simp [ok])]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

theorem width4 (bs : Octets) :
    count (252::bs) = some (takeCount 4 bs) := by
  let input := [blob (252::bs)]
  let m := Code.before vm p 5 input ()
  have h : Code.invoke vm p 6 input () =
      Code.resume 37 22 (some (split 4 bs,m)) := rfl
  rw [count,execute,Code.evaluate,Code.eval,show 17 = 6+11 from rfl,Code.invoke_add,h,split,takeCount]
  by_cases ok : 4 ≤ bs.length
  · rw [ite_eq_left ok,ite_eq_left ok]
    let u := (m.write 37 (.present (.pair (blob (bs.take 4)) (blob (bs.drop 4))))).slots
    let e : Frame := ⟨22,[],()⟩
    let k := e.before vm p u 2
    have step : vm.run p (e.start u) 3 = Code.resume 45 43
        ((integer 4 (bs.take 4)).map (·,k)) := rfl
    have seed : Code.resume 37 22
        (some (.present (.pair (blob (bs.take 4)) (blob (bs.drop 4))),m)) = e.start u := rfl
    rw [seed,show 11 = 3+8 from rfl,Machine.run_add,step,integer,ite_eq_left (by simp [ok])]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

theorem width8 (bs : Octets) :
    count (253::bs) = some (takeCount 8 bs) := by
  let input := [blob (253::bs)]
  let m := Code.before vm p 5 input ()
  have h : Code.invoke vm p 6 input () =
      Code.resume 52 24 (some (split 8 bs,m)) := rfl
  rw [count,execute,Code.evaluate,Code.eval,show 17 = 6+11 from rfl,Code.invoke_add,h,split,takeCount]
  by_cases ok : 8 ≤ bs.length
  · rw [ite_eq_left ok,ite_eq_left ok]
    let u := (m.write 52 (.present (.pair (blob (bs.take 8)) (blob (bs.drop 8))))).slots
    let e : Frame := ⟨24,[],()⟩
    let k := e.before vm p u 2
    have step : vm.run p (e.start u) 3 = Code.resume 63 47
        ((integer 8 (bs.take 8)).map (·,k)) := rfl
    have seed : Code.resume 52 24
        (some (.present (.pair (blob (bs.take 8)) (blob (bs.drop 8))),m)) = e.start u := rfl
    rw [seed,show 11 = 3+8 from rfl,Machine.run_add,step,integer,ite_eq_left (by simp [ok])]
    rfl
  · rw [ite_eq_right ok,ite_eq_right ok]
    rfl

end Reader
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

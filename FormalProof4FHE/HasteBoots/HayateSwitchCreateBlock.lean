module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateMachine

@[expose] public section
/-! Compute the bounded request length, fill that prefix and open the exact iterator over its words. -/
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

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
variable (cap : V) (t : Supply) (x : Bytes) (n : ℕ)


def request (n : ℕ) := min (n+1) 2048

theorem request_pos : 0 < request n := lt_min (Nat.succ_pos n) (by decide)
theorem request_bound : request n ≤ n+1 := min_le_left _ _

def ready : Entry :=
  let e := work cap t x (n+1)
  ⟨14,(15,.ptr scratch)::(scratch,.custom (.allocated (request n*8)))::e.live,e.state⟩

def filled : Entry :=
  let e := work cap (later t (request n)) x (n+1)
  let buf := (first t (request n)).flatMap wordBytes
  ⟨20,(14,.ptr scratch)::(scratch,bytes buf)::e.live,e.state⟩

theorem index_path :
    Code.Path sampleVM Code.sampleSetup (work cap t x (n+1)) 5 (ready cap t x n) := by
  intro b
  let m := (work cap t x (n+1)).before sampleVM Code.sampleSetup b 4
  let len := request n * 8
  have step : sampleVM.run Code.sampleSetup ((work cap t x (n+1)).start b) 5 =
      Code.resume 15 14 (if len % 2^64 ≤ 16384 then
          some (.ptr scratch,m.write scratch (.custom (.allocated (len % 2^64)))) else none) := rfl
  have bound : len ≤ 16384 := Nat.mul_le_mul_right 8 (min_le_right _ 2048)
  rw [step,Nat.mod_eq_of_lt (bound.trans_lt (by decide : 16384 < 2^64)),ite_eq_left bound]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fill_path :
    Code.Path sampleVM Code.sampleSetup (ready cap t x n) 4 (filled cap t x n) := by
  intro b
  let e := ready cap t x n
  let m := e.before sampleVM Code.sampleSetup b 0
  have step : sampleVM.run Code.sampleSetup (e.start b) 1 =
      Code.resume 21 15 (show Step from do
        let (v,buf,s) ← fill t (request n*8) cap
        pure (v,{m.write scratch buf with state := ⟨s,x,false⟩})) := rfl
  rw [show 4 = 1+3 by rfl,Machine.run_add,step,fill_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem open_path :
    Code.Path sampleVM Code.sampleSetup (filled cap t x n) 3
      (scan cap (later t (request n)) x (n+1) (first t (request n))) := by
  intro b
  let e := filled cap t x n
  let m := e.before sampleVM Code.sampleSetup b 0
  have step : sampleVM.run Code.sampleSetup (e.start b) 1 =
      Code.resume 30 23 (some (chunks (pieces ((first t (request n)).flatMap wordBytes)),m)) := rfl
  rw [show 3 = 1+2 by rfl,Machine.run_add,step,parts]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem request_path :
    Code.Path sampleVM Code.sampleSetup (work cap t x (n+1)) 12
      (scan cap (later t (request n)) x (n+1) (first t (request n))) :=
  ((index_path cap t x n).trans (fill_path cap t x n)).trans (open_path cap t x n)

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

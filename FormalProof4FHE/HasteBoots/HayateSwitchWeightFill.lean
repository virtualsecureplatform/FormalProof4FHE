module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightLanes

@[expose] public section
/-! Simulate the indexed zip and each mutation of the reusable array of eight byte buffers. -/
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

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)

namespace Batch
variable (H : Hash) (g : ℕ) (xs : Values) (old : Buffers) (j : ℕ)


abbrev Path := Code.Path (vm H encoded) Code.weightBatch

def arg : V := .pair (.ptr owner) (.pair (.word g) (elems xs))
def start : Frame := ⟨0,[(2,arg g xs),(owner,buffers old)],[]⟩

def filling (pc : ℕ := 11) (extra : Live Data := []) : Frame :=
  ⟨pc,[(3,.ptr owner),(5,.word g),(15,.iter 8 (item xs) j),
       (owner,buffers (current g xs old j))] ++ extra,[]⟩

def got : Frame :=
  ⟨13,[(3,.ptr owner),(5,.word g),(15,.iter 8 (item xs) (j+1)),
       (16,.present (item xs j)),(owner,buffers (current g xs old j))],[]⟩

theorem start_fill (full : xs.length = 2048) : Path H (start g xs old) 6 (filling g xs old 0) := by
  let e : Frame := ⟨6,[(3,.ptr owner),(5,.word g),(9,.iter 8 (zipped slot (chunk xs)) 0),
                       (owner,buffers old)],[]⟩
  have zip : Path H (start g xs old) 3 e := by
    intro b
    let m := (start g xs old).before (vm H encoded) Code.weightBatch b 2
    change Code.Entry.has _ (Code.resume 9 6
      (some (.iter (min 8 (xs.length/256)) (zipped slot (chunk xs)) 0,m)))
    rw [full]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  rw [filling,current_zero]
  exact zip.trans (k := 3) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem read_lane (lt : j < 8) : Path H (filling g xs old j) 1 (got g xs old j) := by
  intro b
  let m := (filling g xs old j).before (vm H encoded) Code.weightBatch b 0
  change Code.Entry.has _ (Code.resume 16 13 (if j < 8 then
    some (.present (item xs j),m.write 15 (.iter 8 (item xs) (j+1))) else some (.absent,m)))
  rw [ite_eq_left lt]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem fill_eq (lt : j < 8) (m : Logged) (hit : m.slots owner = buffers (current g xs old j)) :
    fill encoded m owner j (index g j) (slice xs j) =
      some (.absent,m.write owner (buffers (current g xs old (j+1)))) := by
  rw [fill,hit]
  dsimp only [buffers]
  rw [dite_eq_left lt]
  rw [← current_step _ _ _ _ lt]
  rfl

theorem step (lt : j < 8) :
    Path H (filling g xs old j) 4 (filling g xs old (j+1)) := by
  have write : Path H (got g xs old j) 2 (filling g xs old (j+1) 20) := by
    intro b
    let m := (got g xs old j).before (vm H encoded) Code.weightBatch b 1
    change Code.Entry.has _ (Code.resume 23 20 (fill encoded m owner j (index g j) (slice xs j)))
    rw [fill_eq _ _ old _ lt _ rfl]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ((read_lane H g xs old j lt).trans write).trans (k := 1) fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem steps (le : j ≤ 8) :
    Path H (filling g xs old 0) (4*j) (filling g xs old j) := by
  induction j with
  | zero => exact fun _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | succ j ih =>
    rw [Nat.mul_succ]
    exact (ih (Nat.le_of_succ_le le)).trans (step H g xs old j le)

end Batch

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

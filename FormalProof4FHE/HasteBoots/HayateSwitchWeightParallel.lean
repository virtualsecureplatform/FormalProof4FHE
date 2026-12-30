module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightSplit

@[expose] public section
/-! Indexed collection and ordered recording. The returned rows are independent of the scratch state chosen for each group. -/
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

def rows (H : Hash) (ms : List Log) := ms.map (List.map H)

def workers (run : Batch.Runner) (cap : V) (before : ℕ → Buffers) :
    ℕ → List Values → Option (List (List Digest) × Log)
  | _,[] => some ([],[])
  | g,xs::ys => do
    let (.custom (.digests ds),log) ← Batch.runMut run g xs (before g) cap | none
    let (rs,more) ← workers run cap before (g+1) ys
    pure (ds::rs,log ++ more)

theorem workers_eq (H : Hash) (capture : ℕ → V) (before : ℕ → Buffers)
    (g : ℕ) (xs : List Values) (ok : ∀ x ∈ xs, x.length = 2048) :
    workers (Batch.execute H) (.data 0 capture) before g xs =
      some (rows H (inputs g xs),(inputs g xs).flatten) := by
  induction xs generalizing g with
  | nil => rfl
  | cons y ys ih =>
    rw [workers,← show Batch.invoke H g y (before g) =
        Batch.runMut (Batch.execute H) g y (before g) from rfl,
      Batch.invoke_eq _ _ _ _ _ (ok y (List.mem_cons_self ..)),
      ih _ (fun x hx => ok x (List.mem_cons_of_mem _ hx))]
    rfl

def parallel (run : Batch.Runner) (initCap cap : V) (xs : List Values) : Option (V × Log) := do
  let .custom (.buffers bs) ← initMut initCap | none
  let (ds,log) ← workers run cap (fun _ => bs) 0 xs
  pure (.custom (.groups ds),log)

def batches (xs : Values) : List Log := inputs 0 (groups xs)
def combined (H : Hash) (xs : Values) : V := .custom (.groups (rows H (batches xs)))

theorem parallel_eq (H : Hash) (initCap : V) (capture : ℕ → V) (xs : Values) :
    parallel (Batch.execute H) initCap (.data 0 capture) (groups xs) =
      some (combined H xs,(batches xs).flatten) := by
  rw [parallel,init_eq]
  change (workers (Batch.execute H) (.data 0 capture) _ 0 (groups xs) >>= fun r =>
    some ((Cell.custom (Data.groups r.1)),r.2)) = _
  rw [workers_eq _ _ _ _ _ (full xs)]
  rfl

def first (xs : Values) := (batches xs).flatten
def start (xs : Values) := (groups xs).length*8
def last (xs : Values) := Blocks.serial blockKey (start xs) 255 (tail xs)

theorem all_keys (xs : Values) : first xs ++ last xs = Wire.blocks (xs.map Serialize.lift) := blocks_split xs

theorem size (H : Hash) (xs : Values) : (rows H (batches xs)).length = (groups xs).length := by
  rw [rows,List.length_map,batches,inputs_length]

theorem flat (H : Hash) (xs : Values) : (rows H (batches xs)).flatten = (first xs).map H :=
  List.map_flatten.symm

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

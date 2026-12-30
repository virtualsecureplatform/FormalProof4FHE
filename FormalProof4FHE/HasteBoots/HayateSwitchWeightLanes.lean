module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOracleHash
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeWideBatch
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightHeader
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightInit

@[expose] public section
/-! Mutable lane references, exact slices, wrapping group numbers and the eight-lane hash. -/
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

abbrev Frame := Code.Entry Data Log
def owner := Code.weightBatch.locals.length
def slot : V := .subptr owner [j]
def slice := (xs.drop (j*256)).take 256
def chunk := elems (slice xs j)
def zipped (f h : ℕ → V) (t : ℕ) : V := .pair (f t) (h t)
def enumerate (f : ℕ → V) (t : ℕ) : V := .pair (.word t) (f t)
def item := enumerate (zipped slot (chunk xs)) j

def fill (write : ℕ → Values → Bytes → Option Bytes) (m : Logged) (p i n : ℕ)
    (ys : Values) : Option (V × Logged) := do
  let .custom (.buffers buf) := m.slots p | none
  if h : i < 8 then
    let b ← write n ys (buf ⟨i,h⟩)
    some (.absent,m.write p (buffers (Function.update buf ⟨i,h⟩ b)))
  else none

def vmWith (eight : Buffers → Option (List Digest × Log))
    (write : ℕ → Values → Bytes → Option Bytes) : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 60,[.ptr p] =>
      if p = owner then some (.iter 8 slot 0,m) else none
    | 61,[.custom (.elements ys),.word 256] => some (.iter (ys.length/256) (chunk ys) 0,m)
    | 62,[.iter n f 0,.iter k h 0] => some (.iter (min n k) (zipped f h) 0,m)
    | 63,[.iter n f 0] => some (.iter n (enumerate f) 0,m)
    | 64,[v] | 66,[v] | 67,[v,.fn 68] => some (v,m)
    | 65,[.ptr p] => moveNext m p
    | 0,[.word n,.custom (.elements ys),.subptr p [i]] => fill write m p i n ys
    | 69,[.custom (.buffers buf)] => (eight buf).map fun (out,log) =>
      (.custom (.digests out),{m with state := m.state ++ log})
    | _,_ => none⟩

def vmKernel {W : Type} (k : Sponge.Kernel W) :=
  vmWith fun buf => Shake.execute (Sponge.Wide.primitive k) (List.ofFn buf)

def vm := vmKernel (Sponge.Symbolic.ideal H)

theorem vmKernel_eq {W : Type} (k : Sponge.Kernel W) :
    vmKernel k = vmWith (fun buf => some ((List.ofFn buf).map k.hash,List.ofFn buf)) := by
  apply congrArg vmWith
  funext buf
  rw [Shake.execute_eq,ite_eq_left List.length_ofFn]
  rfl

theorem vm_eq : vm H = vmWith (fun buf => some ((List.ofFn buf).map H,List.ofFn buf)) := by
  rw [vm,vmKernel_eq,Sponge.Symbolic.hash_eq]

def keys (i : Fin 8) := blockKey (g*8+i.val) (slice xs i)
def current : Buffers := fun i => if i.val < j then keys g xs i else old i

theorem current_zero : current g xs old 0 = old := by funext i; simp [current]
theorem current_end : current g xs old 8 = keys g xs := by
  funext i
  exact ite_eq_left i.isLt

def index := ((g*8)%2^64+j)%2^64

theorem index_eq (ys : Values) : blockKey (index g j) ys = blockKey (g*8+j) ys := by
  rw [index,Nat.mod_add_mod,blockKey,Wire.block,show 2^64 = (256:ℕ)^8 by decide,Linked.le_mod]
  rfl

theorem current_step (h : j < 8) :
    Function.update (current g xs old j) ⟨j,h⟩ (blockKey (index g j) (slice xs j)) =
      current g xs old (j+1) := by
  rw [index_eq]
  funext i
  by_cases eq : i = ⟨j,h⟩
  · subst i
    simp [current,keys]
  · have ne : i.val ≠ j := fun bad => eq (Fin.ext bad)
    simp [Function.update_of_ne eq,current,show i.val < j+1 ↔ i.val < j by omega]

end Batch

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

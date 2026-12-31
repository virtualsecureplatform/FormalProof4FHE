module
public import FormalProof4FHE.HasteBoots.HayateJointNativeFork

@[expose] public section
/-! Decode the table context and commitments from the parent
statement. Reconstruct the row counts from the current public layout frame. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open HayateDesign NativeFields
open HayateGoldSix (K)
open NativeRootMessage (Digest)
open Wire Wire.Replay
open HayateDeferredBytes (Layout Evaluations Transforms)
open HayatePayload (Stream)
open HayateStagePrefix (Size)
open HayateDeferredStages (stages)
open HayateDeferredParser (dimension)
open HayateDeferredLayout (Source)
open HayateProfiles (Tape)
open WhirProofBytes (Vec)
set_option maxRecDepth 36000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1024

namespace NativeBatch

variable {r t d n i : ℕ} {w : Fin 1024} {lift : Bool} {p : HayateReadRows.Plan r}
    {pf : Vectors.Proof}

open InputIndexedOracle (World)
open NativeTranscript (Transcript utf8 finishField)
open HayateRustChannel (Reader reply prompted request)
open HayateReply (Available)
open HayateQuantumFold (scalar)
open NativeFieldVector (State)
open HayateRustBatch (channel gamma rho variableAt)
variable {W : World} {s t' : Transcript} {as : List Sextic}
    {xs : List Reader} {j : ℕ} {ps : List (Sextic × Sextic)}

open NativeTranscript (forkChild appendBytes absorb)
open HayateParent (decoded)
open HayateHistory (frames)
open HayateRustFrames (CleanLabel values)
open HayatePayload (fields message)
open HayateTypedInput (suffix)
open TranscriptFrame (Frame lengthLimit decodeAll)
variable {name : String} {old : List Bytes} {u : Input p}


open HayateDeferredBytes (statement layout ntt evaluations)
open NativePrefixCodec (fixed)
variable {parent : Transcript}

variable {coins : Fin (dim p+2) → HayateProfiles.Tape}

open HayateHistory (localKeys isChild scan cost Event)
open HayateChildren (effective)
open HayateRustFrames (Quoted)
open NativeChildSeedView (quote HasHeader)
open InputIndexedOracle (block)
variable {here : List Bytes} {prior : Transcript} {l : String} {z : State}

open HayateConsistency (Log)
variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {es : List Event}
    {k : Fin (dim p+2)} {size : ℕ}

namespace Manifest
open NativePrefixCodec (product)
open NativeByteCodec (digest)
open HayateHistory (Page)
open HayatePayload (atSlot)

structure Config where
  lift : Bool
  count : ℕ
  fits : count < 2^64
  cap : ℕ

def config (p : HayateReadRows.Plan r) : Config :=
  ⟨p.layout.lift,p.count,p.fits,p.layout.cap⟩

def header (g : Config) := product NativeByteCodec.digest (NativePrefixCodec.fixed NativeByteCodec.digest g.count g.fits)

def claim (g : Config) (page : Page) := do
  let msg ← atSlot (HayatePayload.parent page) parentLabel (if g.lift then 0 else 1)
  let (info,_) ← (header g).read msg
  return info

def heights (g : Config) (page : Page) : Option (Fin g.count → ℕ) :=
  if g.lift then do
    let msg ← atSlot (HayatePayload.child page) Seed.layoutLabel 0
    let rows ← NativeExactCodec.read (NativePrefixCodec.fixed layout g.count g.fits) msg
    return fun j => (rows j).1.val
  else some (fun _ => 1)

def build (g : Config) (r : ℕ) (info : Digest × (Fin g.count → Digest))
    (rows : Fin g.count → ℕ) : Option (HayateReadRows.Plan r) :=
  if h : (∑ j, rows j) = r ∧ (g.lift = false → ∀ i, rows i = 1) then
    some ⟨g.count,⟨g.lift,info.1,rows,info.2,g.cap,h.2⟩,h.1,g.fits⟩
  else none

def plan (g : Config) (r : ℕ) (page : Page) : Option (HayateReadRows.Plan r) := do
  let info ← claim g page
  let rows ← heights g page
  build g r info rows

theorem rebuild (p : HayateReadRows.Plan r) :
    build (config p) r (p.layout.ctx,p.layout.commit) p.layout.rows = some p := by
  unfold build
  rw [dite_eq_left ⟨p.size,p.layout.single⟩]
  rfl

variable (a : Path W u pf parent) (es : List Event) (k : Fin (dim p+2))

theorem claim_at (ok : Fits u pf) (ready : Path.parentReady p parent) :
    claim (config p) (a.page es k) = some (u.ctx,p.layout.commit) := by
  have e := (HayateDeferredBytes.parent_claims ..).mp (a.claim_read es k ok ready)
  let tail := (product HayateDeferredBytes.tableList
    (product HayateDeferredBytes.questions evaluations)).encode u.claim
  have eq : (statement p u.ctx).encode u.claim =
      (header (config p)).encode (u.ctx,p.layout.commit) ++ tail := rfl
  change atSlot _ parentLabel (if (config p).lift then 0 else 1) = _ at e
  rw [claim,e,eq]
  simp only [Option.bind_eq_bind,Option.bind_some,NativePrefixCodec.Codec.read_encode]
  rfl

theorem heights_at (v : Valid u pf) (ok : Fits u pf)
    (explicit : p.layout.lift = true → u.explicit = true) :
    heights (config p) (a.page es k) = some p.layout.rows := by
  rw [heights]
  by_cases yes : (config p).lift = true
  · rw [ite_eq_left yes]
    have lift : p.layout.lift = true := yes
    have grouped : u.layouts.isSome = true := v.layout.grouped.trans lift
    obtain ⟨maps,present⟩ := Option.isSome_iff_exists.mp grouped
    have e := (HayateDeferredBytes.layouts ..).mp
      (a.map_read es k v ok maps present (explicit lift))
    change atSlot _ Seed.layoutLabel 0 =
      some ((NativePrefixCodec.fixed layout (config p).count (config p).fits).encode maps) at e
    rw [e]
    simp only [Option.bind_eq_bind,Option.bind_some]
    erw [NativeExactCodec.read_encode (NativePrefixCodec.fixed layout p.count p.fits) maps]
    exact congrArg some (funext fun j => (v.layout.layout maps present j).1)
  rw [ite_eq_right yes]
  exact congrArg some (funext fun j =>
    (p.layout.single (Bool.eq_false_iff.mpr yes) j).symm)

theorem read (v : Valid u pf) (ok : Fits u pf) (ready : Path.parentReady p parent)
    (explicit : p.layout.lift = true → u.explicit = true) (ctx : u.ctx = p.layout.ctx) :
    plan (config p) r (a.page es k) = some p := by
  rw [plan,claim_at a es k ok ready,heights_at a es k v ok explicit,ctx]
  exact rebuild p

end Manifest

end NativeBatch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

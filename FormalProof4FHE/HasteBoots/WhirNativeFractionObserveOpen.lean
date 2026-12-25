module
public import FormalProof4FHE.HasteBoots.WhirNativeFractionObserveTables

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirNativeFractionObserveOpen
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeGroupPacket (opening)
open WhirHonestNativeRegistry (left right)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeUnmask (source)
open WhirHonestNativeVeilReader (input setRow copy)
open WhirHonestNativeOpenings (Assigned)
open WhirHonestNativeContext (payload)
open WhirStageReader (Spec Message read pre)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open InputIndexedOracle Filter Topology
open WhirSharedMachine (shared)
open WhirHonestAdaptivePlan (value)
open OracleProgram (Program)
open WhirMultiObserve (Seen)
open scoped Classical
noncomputable section

variable {A B : Type}

open WhirNativeFractionObserveStable (Stable program vector constant stream octets)

variable (t : Trusted) (x y : Ciphertext 728) (lc : Digest)
    {S R : Type} {q g p : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (fuel : ℕ) (cfg : Spec p 186) (msg : Message cfg)
    (v : Blinding 186) (mem : Memory)

local notation "A" => source v (rows t x y) mem (read cfg pr (pre cfg msg))
local notation "F" => input v mem pr cfg
local notation "C" => setRow cfg F
local notation "M" => copy cfg F msg

open WhirNativeFractionObserveSide (dynamic)
open WhirNativeFractionObserveTables (switched grouped)
open WhirHonestNativeSymbols (opened)
open WhirHonestNativeSwitchPacket (Packet)

set_option maxRecDepth 4096 in
theorem blind (w : World) (valid : WhirTableSlots.Valid (main t x y w lc) (2^39)) :
    ∀ᶠ u in 𝓝 w, ∀ h : WhirTableSlots.Valid (main t x y u lc) (2^39),
      opening t x y u lc h pr grind base fuel cfg msg v mem =
        opening t x y w lc valid pr grind base fuel cfg msg v mem :=
  dynamic pr grind base lc fuel C M A left (grouped t x y lc) w valid

variable (u : Blinding 25) (z : Packet)
local notation "X" => WhirHonestNativeSwitchPacket.data t x y pr u z

set_option maxRecDepth 4096 in
theorem switch :
    Stable (WhirHonestNativeSwitchPacket.opening t x y lc pr grind base fuel u z) := by
  intro w
  have h := dynamic pr grind base lc fuel (WhirHonestNativeSwitchPacket.cfg pr u z)
    (WhirHonestNativeSwitchPacket.msg pr u z) X right (switched lc right (opened X right))
    w (WhirHonestNativeTables.valid right w lc (opened X right))
  exact h.mono fun r eq => eq (WhirHonestNativeTables.valid right r lc (opened X right))

end
end FormalProof4FHE.HasteBoots.WhirNativeFractionObserveOpen

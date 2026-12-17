module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeGroupSide
public import FormalProof4FHE.HasteBoots.WhirHonestNativeOpenings
public import FormalProof4FHE.HasteBoots.WhirHonestNativeContext

@[expose] public section
/-! Feed the selected BR packet to the grouped prover and check its compact payload.
The current registry uses zero row tails. The mask and its tail remain arbitrary. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeGroupPacket
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestNativeRegistry (main)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativePhysical (rows)
open WhirPbsRows (Ciphertext)
open WhirHonestNativeGroupSide (side transcript accepted)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeUnmask (source)
open WhirHonestNativeVeilReader (input setRow copy)
open WhirHonestNativeOpenings (Assigned)
open WhirHonestNativeContext (payload)
open WhirStageReader (Spec Message read pre)
open WhirMainInner (Readers)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (w : World) (lc : Digest)
    (valid : WhirTableSlots.Valid (main t x y w lc) (2^39))
    {S R : Type} {q g p : ℕ} (pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (fuel : ℕ) (cfg : Spec p 186) (msg : Message cfg)
    (v : Blinding 186) (mem : Memory)

local notation "A" => source v (rows t x y) mem (read cfg pr (pre cfg msg))
local notation "F" => input v mem pr cfg
local notation "C" => setRow cfg F
local notation "M" => copy cfg F msg

def opening := side t x y w lc A valid pr grind base fuel C M (payload (main t x y w lc))
def log := transcript t x y w lc A valid pr grind base fuel C M

theorem checked (z : Parent) (plain : v.rows = 0)
    (h : Assigned pr mem v (rows t x y) cfg msg F)
    (pos : 0 < fuel) (small : fuel ≤ 64)
    (safe : WhirHonestCompleteClear.Safe pr fuel w
      (log t x y w lc valid pr grind base fuel cfg msg v mem))
    (good : WhirHonestMining.Good g 267 w) :
    WhirGroundQueries.answer (WhirMainWire.verify lc fuel pr grind base C M _
      (WhirTableInput.payload (opening t x y w lc valid pr grind base fuel cfg msg v mem)
        186 (by decide) z)) w = some () :=
  accepted t x y w lc A valid pr grind base fuel C M (payload (main t x y w lc)) z
    ⟨rfl,plain⟩ h pos small safe good
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeGroupPacket

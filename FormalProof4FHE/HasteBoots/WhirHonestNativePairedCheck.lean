module
public import FormalProof4FHE.HasteBoots.WhirHonestNativePairedWire

@[expose] public section
/-! Run both generated compact payloads through the wire verifier's actual
combined check for the initialized registration. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativePairedCheck
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirStageReader (Package Spec)
open WhirHonestNativePairedWire (left right registry)
open WhirHonestNativeBlinding (Blinding)
open WhirHonestNativeRegistry (main)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirPbsRows (Ciphertext)
open WhirLookupRegistration (Setup)
open WhirOtp (Memory)
open WhirAuxFork (Parent)
open WhirMainStages (bits)
open WhirTableInput (groups payload)
open WhirGroundQueries (answer)
open WhirHonestLoop (Run)
open WhirHonestCompleteCost (price total)
open WhirSharedMachine (shared)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728) (c : Context) (w : World)
    {br ks : Setup} {n m pl pk : ℕ} {l : Spec pl 186} {z : Spec pk 25}
    (p : Package l z br ks n m 11) (a : Memory) (v : Blinding 186) (u : Blinding 25)
    (valid : WhirTableSlots.Valid (main t x y w c.lc) (2^39))

local notation "L" => left p a
local notation "R" => right p a
local notation "reg" => registry p a c.profile v u
local notation "g" => bits c.pow18

def first := WhirHonestNativeGroupPacket.opening t x y w c.lc valid c.profile g
  c.first 9 (L).cfg (L).msg v a
def second := WhirHonestNativeSwitchPacket.opening t x y c.rc c.profile g c.second 9 u R w
local notation "X" => first t x y c w p a v valid
local notation "Y" => second t x y c w p a u

def checks := WhirWireAudit.checks _ _ c.pow18 c.profile c.budget 9 reg
  (groups X 186 (by decide)) (groups Y 25 (by decide)) c.first c.second c.lc c.rc
  (payload X 186 (by decide)) (payload Y 25 (by decide))

def Verified := ∃ ok : WhirTableSlots.Valid (main t x y w c.lc) (2^39), ∀ parent : Parent,
    ∃ obs, Run w (checks t x y c w p a v u ok parent) () obs ∧ obs.length ≤ 150780

theorem priceSum : price 9 41 + price 9 25 = 150780 := by
  rw [WhirHonestCompleteCost.formula,WhirHonestCompleteCost.formula]

set_option maxRecDepth 4096 in
theorem verified
    (bl : WhirHonestNativeMineBound.Pass t x y c.lc c.profile g c.first v w L)
    (dr : WhirHonestNativeSwitchPacket.Pass t x y c.rc c.profile g c.second 9 u R w) :
    Verified t x y c w p a v u := by
  obtain ⟨ok,h⟩ := bl
  refine ⟨ok,fun parent => ?_⟩
  have pass : answer (checks t x y c w p a v u ok parent) w = some () :=
    (WhirHonestPrepare.success w _ _ _).mpr ⟨(),h parent,dr parent⟩
  refine ⟨_,WhirHonestCombined.observed w pass,?_⟩
  rw [← priceSum]
  let s := first t x y c w p a v ok
  let pkg := WhirRootRegistration.packets reg parent
  exact WhirHonestStageRisk.seqCost (shared w)
    (total w c.lc c.profile 9 _ g c.first _ pkg.left.payload (payload s 186 (by decide) parent))
    (fun _ => total w c.rc c.profile 9 _ g c.second _ pkg.right.payload (payload Y 25 (by decide) parent))
end
end FormalProof4FHE.HasteBoots.WhirHonestNativePairedCheck

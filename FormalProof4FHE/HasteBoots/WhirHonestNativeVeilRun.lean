module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeOpenings
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilSeed

@[expose] public section
/-! Select the two blinding polynomials before sampling. The same
lookup success event covers all late choices of parent and body. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeilRun
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready settings)
open WhirHonestNativePublic (Trusted)
open WhirHonestAdaptivePlan (value)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)

open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeVeilPackets (Programmed)
open WhirHonestNativeOpenings (AtJob installed)
open WhirHonestNativeDispatch (fill stable)
open WhirHonestCompleteCollect (base sampled)
open WhirHonestCompleteIssue (Static job)
open WhirHonestQueryInputs (fixed plans sources)
open WhirHonestStreamDesign (Request)
open WhirHonestNativeShared (Success chosen)
open WhirHonestHeader (Header)
open WhirForkVerifier (Wire)
noncomputable section

section
variable (r : Request) (ok : r.table.ready = true) (w : World)
local notation "I" => base r ok
local notation "F" => fixed I
local notation "J" => job r ok w


def Openings (v : Blinding (fixed (base r ok)).base.rl) (u : Blinding (fixed (base r ok)).base.rr) := AtJob r.advice.aux r.layout F w J v u

theorem derivePackets (v : Blinding (fixed (base r ok)).base.rl) (u : Blinding (fixed (base r ok)).base.rr) (pre : Static r ok) (hit : sampled r ok w)
    (set : ∀ k, Programmed (plans I k) v u) : Openings r ok w v u := by
  have built := WhirHonestCompleteInstalled.valid r.advice.aux r.layout F w (plans I) J
    pre.attempts pre.route (sources I) pre.stable pre.result pre.first pre.sep r.fields hit
  have prog : Programmed (J).seed v u := by rw [hit.seed]; exact set _
  exact installed r.advice.aux r.layout F w J v u prog built
end

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r

open WhirHonestNativeVeilSeed (programmed)
variable (w : World)
local notation "U" => chosen t x y c d e L H a first second w
local notation "T" => setup t x y U
local notation "good" => ready t x y U

theorem packets (h : Success t x y c d e L H a first second w)
    (head : Header) (g : Wire (U).c.k) : Openings (fill T head g) good w v u :=
  derivePackets (fill T head g) good w v u (stable T good head g (settings t x y U))
    (h.all head g).1 (programmed t x y c d e l r a first second v u
      (value (WhirHonestNativeSelect.select t x y c d e L H a first second) w))

def Ready := WhirHonestNativeReceipts.Certified t x y c d e L H a first second w ∧
  ∀ (head : Header) (g : Wire (U).c.k), Openings (fill T head g) good w v u

theorem bound :
    law {world | ¬ Ready t x y c d e l r a first second v u world} ≤ 1 / 2^128 := by
  refine (MeasureTheory.measure_mono ?_).trans
    (WhirHonestNativeShared.bound t x y c d e L H a first second)
  intro world bad h
  exact bad ⟨WhirHonestNativeReceipts.certify t x y c d e L H a first second world h,
    packets t x y c d e l r a first second v u world h⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeilRun

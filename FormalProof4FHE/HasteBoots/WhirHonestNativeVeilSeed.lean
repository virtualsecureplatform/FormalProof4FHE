module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeVeilPackets

@[expose] public section
/-! Install the two blinding inputs before choosing either header. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeVeilSeed
open InputIndexedOracle NativeTranscript
open WhirHonestNativeStage (Stage)
open WhirHonestNativeLookup (Tables brSizes ksSizes br ks)
open WhirHonestNativeJob (plan)
open WhirHonestNativeConfig (Context)
open WhirHonestNativeSeed (setup ready)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeRoute (withHeads)
open WhirGkrTerminal (Data)
open WhirPbsRows (Ciphertext)
open WhirOtp (Memory)

open WhirHonestNativeBlinding (Blinding install)
open WhirHonestNativeVeilPackets (Programmed)
open WhirHonestCompleteCollect (base)
open WhirHonestQueryInputs (plans)
noncomputable section

variable (t : Trusted) (x y : Ciphertext 728)
    (c : Context) {b : Tables brSizes} {z : Tables ksSizes}
    (d : Data (br b)) (e : Data (ks z))
    (l : Stage (plan d e).left d 186) (r : Stage (plan d e).right e 25)
    (a first second : Memory) (v : Blinding 186) (u : Blinding 25)
local notation "L" => install v l
local notation "H" => install u r

theorem programmed (bs : Input × Input) (k : NativeRootMessage.Digest) :
    let q := withHeads c d e L H a first second bs
    Programmed (plans (base (setup t x y q) (ready t x y q)) k) v u := by
  intro q
  exact ⟨fun _ => ⟨rfl,rfl⟩,fun _ => ⟨rfl,rfl⟩,rfl,rfl⟩


end
end FormalProof4FHE.HasteBoots.WhirHonestNativeVeilSeed

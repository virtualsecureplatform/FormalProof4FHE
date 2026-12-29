module
public import FormalProof4FHE.HasteBoots.HayateLookupDigits
public import FormalProof4FHE.HasteBoots.HayateRegistryReader

@[expose] public section
/-!
# Canonical digits on all candidates satisfying the parsed lookups

The same accepted lookup message fixes the registry for every
candidate. After descent to the base field, validity of that
candidate gives the actual eight byte or thirteen limb equations.
-/
namespace FormalProof4FHE.HasteBoots.HayateLookupRecovery

open HayateHistory (Page)
open HayateBundles (Tuple Code Matrix)
open HayateLookupRead (rotation switching decoded)
open HayateReadPhases (mid)
open HayateBranches (announced)
open HayateLocations (count keyCount Version)
open HayateGkr (Data)
open HayateMapping (digits switchingDigits)
open HayateGate (Round)
open NativeBlindRotation (digit)
open HayateTransform (diff mask)
open HayateLookupDigits (main_digits key_digits)
open HayateRouting (native_of)
open HayateBase (overBase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 18000

variable {v : Version} {k e i n : ℕ} {z : Page} (size : k ≤ 2^e)
include size

theorem rotation_digits {t : Data (Tuple (count v k)) 17 (20+e)}
    (parsed : mid (20+e) 0 z (rotation v k e z i) i = some (announced t i))
    {c : Code n 18} {ys : Matrix n (count v k)} (base : overBase c ys)
    {u : Tuple (count v k)} (mem : u ∈ c.list ys) (ok : t.valid u)
    (g : Fin k) (r : Round) (b : Bool) (j : Fin 8) :
    digit 8 j (diff (digits v g u r) b) = digits v g u r b j := by
  have read := (decoded HayateLookupRequests.main (HayateLookupSources.rotation v k e)
    (by decide) (2^e*2^21) 0 0 z i _ t).mp parsed
  exact (main_digits g size read.2.1 (native_of base mem) r).decode ok b j

theorem switching_digits {t : Data (Tuple (keyCount k)) 12 (10+e)}
    (parsed : mid (10+e) 1 z (switching v k e z i) i = some (announced t i))
    {c : Code n 11} {ys : Matrix n (keyCount k)} (base : overBase c ys)
    {u : Tuple (keyCount k)} (mem : u ∈ c.list ys) (ok : t.valid u)
    (g : Fin k) (b : Bool) (j : Fin 13) :
    digit 5 j (mask (switchingDigits g u b)) = switchingDigits g u b j := by
  have read := (decoded HayateLookupRequests.key (HayateLookupSources.switched v k e)
    (by decide) (k*2^11) 1 18 z i _ t).mp parsed
  exact (key_digits g size read.2.1 (native_of base mem) b).decode ok j

end
end FormalProof4FHE.HasteBoots.HayateLookupRecovery

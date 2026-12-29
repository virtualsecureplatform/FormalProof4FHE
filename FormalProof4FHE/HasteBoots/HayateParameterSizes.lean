module
public import FormalProof4FHE.HasteBoots.HayatePrefetch

@[expose] public section
/-!
# Byte lengths for verifier initialization

The upper bound is attained by the rotation helper in the
first two profiles. All eight requests are outside the challenge
domain and use a constant 64-byte response size.
-/
namespace FormalProof4FHE.HasteBoots.HayateParameterSizes

open HayateParameterBytes (inputs)
open Protocol16VirtualAndQromSecurity (Protocol16BlowupProfile)
set_option maxHeartbeats 2400000
set_option maxRecDepth 26000

def sizes : Protocol16BlowupProfile → List ℕ
  | .b2_unitCol => [379,1828,1830,1821,1820,84,265,81]
  | .b4_unitCol => [379,1828,1830,1821,1818,84,265,81]
  | .b8_unitCol => [371,1824,1826,1817,1816,80,265,77]

theorem lengths (p : Protocol16BlowupProfile) :
    (inputs p).map List.length = sizes p := by
  cases p <;> decide +kernel

theorem limit (p : Protocol16BlowupProfile) : ∀ n ∈ sizes p, n ≤ 1830 := by
  cases p <;> decide +kernel

theorem fits (p : Protocol16BlowupProfile) {m : ℕ} (h : 1830 ≤ m) :
    HayatePrefetch.Fits m (inputs p) := by
  refine ⟨fun x mem => le_trans (limit p x.length ?_) h,HayateParameterBytes.disjoint p⟩
  rw [← lengths]
  exact List.mem_map_of_mem mem

end FormalProof4FHE.HasteBoots.HayateParameterSizes

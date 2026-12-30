module
public import FormalProof4FHE.HasteBoots.HayateQueryRefinementBounds

@[expose] public section
/-!
# Shared late-round query count optimum

Fix the first two counts, require both roles to use u in round 2 and
LiftWHIR to use v in round 3. Minimize 2u + v under the per-round
budgets and a joint cap on the seven query terms. The objective counts
draws before deduplication, independent of proof encoding and leaf size.
-/
namespace FormalProof4FHE.HasteBoots.HayateQueryOptimum
open Protocol16VirtualAndQromSecurity WhirParameters LiftWhirAndGkr WhirClassicalRounds
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000

variable (p : Protocol16BlowupProfile) (pq : Bool)

def base := (schedule p pq true).logBlowup
def price := 2 * (late p pq).1 + (late p pq).2
def floorU := minimum pq (base p pq + 2)
def floorV := minimum pq (base p pq + 4)

def querySum (u v : ℕ) : ℚ :=
  4 * round7AgreementUpper (base p pq) ^ draws (schedule p pq true) 0 +
  2 * round7AgreementUpper (base p pq + 2) ^ u +
  round7AgreementUpper (base p pq + 4) ^ v

def cap : ℚ := 1 / ((2 ^ bits p pq : ℕ) : ℚ)

theorem frontier :
    base p pq ≤ 3 ∧
    price p pq ≤ 2 * (floorU p pq + 5) + floorV p pq ∧
    querySum p pq (late p pq).1 (late p pq).2 ≤ cap p pq ∧
    ∀ j : Fin 5, let u := floorU p pq + j.val
      2 * u + floorV p pq < price p pq →
        cap p pq < querySum p pq u (price p pq - (2*u+1)) := by
  cases p <;> cases pq <;> decide +kernel

theorem optimal {u v : ℕ}
    (hu : round7AgreementUpper (base p pq+2) ^ u ≤ target pq)
    (hv : round7AgreementUpper (base p pq+4) ^ v ≤ target pq)
    (sum : querySum p pq u v ≤ cap p pq) :
    price p pq ≤ 2*u + v := by
  obtain ⟨small,maxPrice,_,fail⟩ := frontier p pq
  have ulo : floorU p pq ≤ u := (least pq ⟨base p pq+1,by omega⟩ u).mp hu
  have vlo : floorV p pq ≤ v := (least pq ⟨base p pq+3,by omega⟩ v).mp hv
  by_contra! cheap
  have bad := fail ⟨u-floorU p pq,by omega⟩
  change 2 * (floorU p pq + (u-floorU p pq)) + floorV p pq < price p pq → _ at bad
  rw [Nat.add_sub_of_le ulo] at bad
  obtain ⟨lo,hi,_⟩ := exact_powers pq ⟨base p pq+3,by omega⟩
  apply (not_lt.mpr sum)
  apply lt_of_lt_of_le (bad (by omega))
  exact add_le_add_right (pow_le_pow_of_le_one lo.le hi.le (by omega)) _

end FormalProof4FHE.HasteBoots.HayateQueryOptimum

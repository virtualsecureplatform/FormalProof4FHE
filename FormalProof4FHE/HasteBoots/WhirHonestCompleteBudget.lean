module
public import FormalProof4FHE.HasteBoots.WhirHonestCompletePair

@[expose] public section
/-! Budget all verifier phases using public dimensions, including both passes through each stage. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteBudget
open InputIndexedOracle NativeTranscript
open WhirLogSelection (Case)
open WhirHonestCompleteCost (price formula)
open WhirHonestProducerCost (budget)
open WhirHonestStreamPrice (cap)
open WhirHonestCompletePair (Supplied run)
open WhirHonestCompleteStart (Receipts)
open WhirHonestCompleteLogs (Pair)
open WhirHonestCompletePrelude (Branches)
open WhirHonestCompleteBody (body)
open WhirHonestCompleteClear (Safe)
open WhirHonestMining (Good)
open WhirAuxFork (Parent)
open WhirForkVerifier (Wire)
noncomputable section

variable (c : Case) (extra : ℕ)

def lookup := budget c.fuel c.attempts c.br c.ks

def total := extra + (lookup c + (c.rl+c.rr+8)*(c.fuel+3) +
    (price c.fuel c.gl + price c.fuel c.gr)) + WhirHonestCompleteResponse.budget c.fuel c.k

theorem closed :
    total c extra = extra + lookup c + (c.rl+c.rr+2*c.k+66)*(c.fuel+3) +
      (c.gl+c.gr)*2121 + 21028 := by
  rw [total,formula,formula,WhirHonestCompleteResponse.formula]
  ring

theorem fits (roots : ℕ) (eq : extra = roots + (lookup c + (c.rl+c.rr+8)*(c.fuel+3)) + roots)
    (fuel : c.fuel ≤ 32) (size : c.k ≤ 2^32) (groups : c.gl+c.gr ≤ 2^32)
    (rows : c.rl+c.rr ≤ 2^40) (paths : lookup c ≤ 2^43) (small : roots ≤ 2^32) :
    total c extra ≤ cap := by
  rw [closed,eq]
  have stage := Nat.mul_le_mul (Nat.add_le_add_right rows 8) (Nat.add_le_add_right fuel 3)
  have all := Nat.mul_le_mul (show c.rl+c.rr+2*c.k+66 ≤ 2^40+2*2^32+66 by omega)
    (Nat.add_le_add_right fuel 3)
  unfold cap
  omega

theorem receipts (w : World) (a : Parent) (f : Wire c.k)
    (hl : 0 < c.gl) (hr : 0 < c.gr) (l r : List Observation)
    (pos : 0 < c.fuel) (x : Safe c.d c.fuel w l) (y : Safe c.d c.fuel w r)
    (good : Good (if c.pow18 then 18 else 17) 267 w)
    (br : ∃ xs, Branches c hl hr w a (body f) xs ∧ xs.length ≤ lookup c)
    (stages : ∃ i j, Pair w c a i j)
    (main : Supplied c hl hr a w l r)
    (room : total c extra ≤ cap) : Receipts w a c f extra := by
  obtain ⟨xs,pass,le⟩ := br
  obtain ⟨i,j,pair⟩ := stages
  obtain ⟨ys,checked,bound⟩ := run c hl hr a w l r main pos x y good
  exact ⟨hl,hr,xs,i,j,ys,pass,pair,checked,
    (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.add_le_add
      (Nat.add_le_add le le_rfl) bound)) le_rfl).trans room⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteBudget

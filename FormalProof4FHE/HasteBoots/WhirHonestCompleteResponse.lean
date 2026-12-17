module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteTail

@[expose] public section
/-! A successful honest generation gives a bounded response under any agreeing parent rule. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteResponse
open InputIndexedOracle NativeTranscript
open WhirHonestAdaptivePlan (cost value)
open WhirHonestParentReplay (respond agrees)
open WhirHonestParentPrice (bound)
open WhirHonestCompleteReplay (aux)
open WhirHonestCompletion (Complete)
open WhirHonestProver (throughEta generate)
open WhirHonestCompiled (spec)
open WhirLogSelection (Case)
open WhirForkPath (Public)
open WhirAuxFork (Parent)
open WhirOtp (Memory)
open WhirForkVerifier (Wire Output)
open WhirGoldFour (K)
open WhirHonestChain (Nonces)
noncomputable section

def budget (fuel k : ℕ) := WhirHonestEtaProgram.cost fuel k + WhirHonestCompleteTail.budget fuel

theorem formula (fuel k : ℕ) : budget fuel k = (2*k+20)*(fuel+3) + 10690 := by
  rw [budget,WhirHonestCompleteTail.formula]
  unfold WhirHonestEtaProgram.cost WhirHonestDrawCost.budget
  ring

def rows (c : Case) := WhirMultiplicity.publicData c.ctx (spec c)

variable (c : Case) (p : Parent) (a b d : Memory) (w : World)
  (ref : Public c.n c.m c.k) (seed : Wire c.k) (v : ℕ → K) (ns : Nonces)

abbrev config := let _ := c.nz; aux c.pow18 c.d ref

theorem prefixCost :
    cost (throughEta (config c ref) w c p a b d seed v) w ≤
      WhirHonestEtaProgram.cost c.fuel c.k := by
  let _ := c.nz
  let digest := WhirHonestBase.maskRoot w c.ctx
    (WhirHonestSource.mask (config c ref).first.w v)
  exact WhirHonestEtaProgram.bounded c.d c.ctx (spec c) p a b d seed c.fuel v digest
    (WhirSharedMachine.shared w)

theorem response (ok : Complete p a b d w v (config c ref) c seed ns)
    (other : Public c.n c.m c.k) (eq : agrees other (rows c) p) :
    let _ := c.nz
    ∃ f o tr, generate (config c ref) w c p a b d seed v ns = some (f,o,tr) ∧
      value (respond c.pow18 c.d other bound c.fuel p f) w = some (p,f,o) ∧
      cost (respond c.pow18 c.d other bound c.fuel p f) w ≤ budget c.fuel c.k := by
  let _ := c.nz
  obtain ⟨f,o,tr,gen,_,ok⟩ := ok
  obtain ⟨hit,price⟩ := WhirHonestCompleteReplay.complete c.pow18 c.d (rows c) c.fuel
    p f o w ref _ tr ok other eq
  refine ⟨f,o,tr,gen,hit,?_⟩
  rw [price]
  exact Nat.add_le_add (prefixCost c p a b d w ref seed v)
    (WhirHonestCompleteTail.limit w c.d (rows c) p f c.fuel o _ c.pow18 ok.1)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteResponse

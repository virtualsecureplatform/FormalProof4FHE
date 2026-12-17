module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeMaskRisk
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLimit

@[expose] public section
/-! Charge the actual auxiliary search, including failed selectors, to the adaptive history. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCost
open InputIndexedOracle NativeTranscript
open WhirHonestAdaptivePlan (cost value charge)
open WhirHonestLayout (Layout standalone)
open WhirHonestHeader (Header)
open WhirHonestParent (Early)
open WhirOodBinding (Auxiliary)
open WhirLogSelection (Case)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirHonestEtaSelector (program resume budget)
open WhirHonestCompleteLimit (limit formula)
open WhirHonestCompleteMine (mine)
open WhirHonestChain (Setup)
open WhirForkExecution (Check)
open WhirGroundQueries (answer)
open WhirHonestPostRisk (schedule commands)
open WhirHonestPrepare (success)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (h : Header) (a b d : Memory) (v : ℕ → K) (w : World)

private theorem fuel (x : Setup) (hit : answer (program aux l c h a b d v) w = some x) :
    x.fuel = c.fuel := by
  unfold program at hit
  obtain ⟨t,_,hs⟩ := (success _ _ _ _).mp hit
  unfold resume at hs
  obtain ⟨digest,_,go⟩ := (success _ _ _ _).mp hs
  obtain ⟨fo,_,last⟩ := (success _ _ _ _).mp go
  change some (WhirHonestProver.start c t.p t.a t.b t.d t.v fo.1 fo.2) = some x at last
  cases Option.some.inj last
  rfl

private theorem chargeTail (sel : Check Setup) (price fuel : ℕ)
    (size : cost sel w ≤ price)
    (same : ∀ x, answer sel w = some x → x.fuel = fuel) :
    cost (schedule aux sel) w ≤ commands fuel price g := by
  unfold schedule WhirForkExecution.next commands
  rw [charge]
  apply Nat.add_le_add size
  cases eq : value sel w with
  | none => exact Nat.zero_le _
  | some x =>
    rw [← same x eq]
    exact WhirHonestPostChain.bounded aux x 267 w

theorem bounded (early : Early l) :
    cost (mine aux l c h a b d v) w ≤ limit l c g :=
  chargeTail aux w (program aux l c h a b d v) _ _ (budget aux l c h a b d v w early)
    (fuel aux l c h a b d v w)

theorem numeric (bits : g = 17 ∨ g = 18) (hf : c.fuel = 9) (hk : c.k = 11) :
    cost (mine aux standalone c h a b d v) w ≤ 2^29 := by
  refine (bounded aux standalone c h a b d v w WhirHonestParent.early).trans ?_
  rw [formula,WhirHonestFourRoots.standalone,hf,hk]
  rcases bits with rfl|rfl <;> decide
end
end FormalProof4FHE.HasteBoots.WhirHonestNativeMaskCost

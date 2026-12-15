module
public import FormalProof4FHE.HasteBoots.WhirGateBalance

@[expose] public section
/-! Encode the honest sumcheck in the verifier's quartic batch format. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestBatch
open WhirGoldFour (K)
open WhirGateLayout (Circuit terminal)
open WhirGateCubic (Vec)
open WhirGateSteps (Msg)
open WhirGateWire (Four values)
open WhirGateLoop (Batch poly result Checks)
open WhirOtp (Memory)
open WhirPbsWord (memory)
open WhirGateBalance (balanced y)
open WhirGateMessages (message claim)
open WhirGateHonest (sent)
noncomputable section

def pack (p : Msg) : Four := fun i => WhirClaimWords.encode (p i) (fun _ => false)

theorem unpack (p : Msg) : values (pack p) = p := by
  funext i
  exact WhirClaimWords.decoded _ _

variable {n m k : ℕ} (c : Circuit n m k) (a : Memory) (lin : K) (r : Vec k) (rho : K) (z : Vec k)

def batch : Batch k where
  y := WhirClaimWords.encode (y c a lin) (fun _ => false)
  polys i := pack (message c a (memory c a) r rho z i)
  sent := pack (sent c a (balanced c a) z)
  rs := r
  rho := rho
  zs := z

theorem prior (z' : Vec k) (i : Fin k) (eq : ∀ j < i, z j = z' j) :
    (batch c a lin r rho z).polys i = (batch c a lin r rho z').polys i :=
  congrArg pack (WhirGateMessages.causal _ _ _ _ _ z z' i eq)

theorem polynomial (i : Fin k) :
    poly (batch c a lin r rho z) i = message c a (memory c a) r rho z i :=
  unpack _

variable [NeZero k]

theorem claims (j : ℕ) (le : j ≤ k) :
    WhirGateLoop.claim (batch c a lin r rho z) j = claim c a (memory c a) r rho z j := by
  cases j with
  | zero =>
    rw [WhirGateLoop.claim,polynomial,WhirGateMessages.before]
    rfl
  | succ i =>
    have hi : Fin.ofNat k i = ⟨i,le⟩ := Fin.ext (Nat.mod_eq_of_lt le)
    rw [WhirGateLoop.claim,hi,polynomial]
    exact WhirGateMessages.after _ _ _ _ _ _ ⟨i,le⟩

theorem checks (nz : rho ≠ 0) : Checks (batch c a lin r rho z) := by
  refine ⟨nz,fun i => ?_⟩
  rw [claims _ _ _ _ _ _ _ i.isLt.le,polynomial,WhirGateMessages.before]

def endData := terminal c (result (batch c a lin r rho z))
def bound := (endData c a lin r rho z).bind a (balanced c a)

theorem consistent : (bound c a lin r rho z).Consistent := by
  apply WhirGateHonest.terminal_ok
  · exact unpack _
  · change WhirGateLoop.claim (batch c a lin r rho z) 0 = _
    rw [claims _ _ _ _ _ _ _ (Nat.zero_le k),WhirGateMessages.start]
    rfl
  · change WhirGateLoop.claim (batch c a lin r rho z) k =
      WhirGateCubic.masked c a (balanced c a) r rho z
    rw [claims _ _ _ _ _ _ _ le_rfl,WhirGateMessages.finish,WhirGateBalance.same]

theorem linear : (bound c a lin r rho z).y = y c a lin :=
  WhirClaimWords.decoded _ _

theorem scale : (bound c a lin r rho z).rho = rho := rfl

end
end FormalProof4FHE.HasteBoots.WhirHonestBatch

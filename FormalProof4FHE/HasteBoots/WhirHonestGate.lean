module
public import FormalProof4FHE.HasteBoots.WhirHonestLoop

@[expose] public section
/-! Generate the actual honest batch on the shared response function,
then run the verifier on the resulting proof with the same log. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestGate
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirGateCubic (Vec)
open WhirGateLayout (Circuit)
open WhirGateWire (yFrame endFrame values)
open WhirGateSteps (boolean)
open WhirGateLoop (Batch)
open WhirGateTransfer (rTag zTag)
open WhirGateReplay (rhoTag)
open WhirForkExecution (Check Gate next scalar cubic prior gate)
open WhirHonestLoop (Run Frames Causal rest draw join parts done pure_run replay)
open WhirHonestBatch (batch)
open WhirOtp (Memory)
noncomputable section

variable {n m k : ℕ} (pr : Digest) (fuel : ℕ) (c : Circuit n m k) (a : Memory) (lin : K)

def empty : Frames k := fun _ _ => ⟨[],fun _ => True,id⟩

def frames (r : Vec k) (rho : K) : Frames k :=
  fun z i => cubic i.val ((batch c a lin r rho z).polys i)

theorem causal (r : Vec k) (rho : K) : Causal (frames c a lin r rho) := by
  intro u v i h
  rw [frames,frames,WhirHonestBatch.prior c a lin r rho u v i h]

def initial := WhirClaimWords.encode (WhirGateBalance.y c a lin) (fun _ => false)

def proof (b : Batch k) : Gate k := ⟨b.y,b.polys,b.sent⟩

def generate (pre : Input) : Check (Input × Batch k) :=
  next (draw pr fuel rTag k empty (pre ++ yFrame (initial c a lin))) fun r =>
  next (scalar pr fuel rhoTag r.post) fun rho =>
  WhirForkExecution.guard (rho.2 ≠ 0) <|
  next (draw pr fuel zTag k (frames c a lin r.xs rho.2) rho.1) fun z =>
    let b := batch c a lin r.xs rho.2 z.xs
    .pure (some (z.post ++ endFrame b.sent,b))

variable [NeZero k]

theorem valid (r : Vec k) (rho : K) (z : Vec k) (nz : rho ≠ 0) (i : Fin k) :
    let b := batch c a lin r rho z
    let s := frames c a lin r rho z
    (s i).valid (prior s z (boolean (values (b.polys 0))) i) := by
  let b := batch c a lin r rho z
  have eq := (WhirHonestBatch.checks c a lin r rho z nz).2 i
  change boolean (WhirGateLoop.poly b i) = _
  rw [eq]
  unfold prior
  split
  next h =>
    rw [h,WhirGateLoop.claim]
    rfl
  next h =>
    let j : Fin k := ⟨i.val-1,by omega⟩
    have le : i.val = j.val + 1 := by dsimp [j]; omega
    have iden : Fin.ofNat k j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    conv => lhs; rw [le,WhirGateLoop.claim,iden]
    rfl

variable {w : World} {log : List Observation} {pre : Input} {out : Input × Batch k}

theorem accepted (h : Run w (generate pr fuel c a lin pre) out log) :
    Run w (gate pr fuel (proof out.2) pre) out log ∧
    out.2.rho ≠ 0 ∧ out.2 = batch c a lin out.2.rs out.2.rho out.2.zs := by
  unfold generate at h
  obtain ⟨r,l,t,first,h1,rfl⟩ := parts h
  obtain ⟨rho,s,u,scale,h2,rfl⟩ := parts h1
  unfold WhirForkExecution.guard at h2
  split at h2
  next nz =>
    obtain ⟨z,v,q,last,h3,rfl⟩ := parts h2
    obtain ⟨rfl,rfl⟩ := done h3
    have rs := replay pr fuel rTag (c := 0) (fun _ _ _ _ => rfl) first (fun _ => True.intro)
    have zs := replay pr fuel zTag (causal c a lin r.xs rho.2) last
      (valid c a lin r.xs rho.2 z.xs nz)
    refine ⟨?_,nz,rfl⟩
    rw [gate]
    refine join rs (join scale ?_)
    rw [WhirForkExecution.guard,ite_eq_left nz]
    exact join zs (pure_run _ _)
  next =>
    change (none,[]) = (some out,u) at h2
    simp at h2

theorem consistent (h : Run w (generate pr fuel c a lin pre) out log) :
    ((WhirGateLayout.terminal c (WhirGateLoop.result out.2)).bind a
      (WhirGateBalance.balanced c a)).Consistent := by
  rw [(accepted _ _ _ _ _ h).2.2]
  exact WhirHonestBatch.consistent _ _ _ _ _ _

end
end FormalProof4FHE.HasteBoots.WhirHonestGate

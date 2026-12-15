module
public import FormalProof4FHE.HasteBoots.WhirHonestRefresh

@[expose] public section
/-! Replaying with the generated chains leaves the guarded producer
itself unchanged. A matched recipe therefore needs no second run. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestMatch
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirLookupRegistration (Setup)
open WhirGkrLayout (Chain)
open WhirOtp (Memory)
open WhirHonestCommitPlan (Fields)
open WhirStageReader (Spec)
open WhirHonestPackageSampler (Recipe left right)
open WhirHonestProducerPair (generate output)
open WhirHonestGuardedProducer (checked keep)
open WhirHonestDenominatorPair (Pair GoodPair)
open WhirHonestRefresh (Fits recipe plans)
open WhirHonestLoop (Run)
open WhirHonestStageRegistry (Ready)
noncomputable section

variable {s t : Setup} {n m k i pl pk rl rr : ℕ} {l : Spec pl rl} {z : Spec pk rr}
    (pr : Digest) (fuel attempts : ℕ) (a : Memory) (u : Recipe l z s t n m k)
    (h : Fields i k) (v : Fin 4 → Digest) (b : Chain s n m) (d : Chain t n m)
    (ok : Fits u b d)

theorem program (bl : Chain s n m) (dr : Chain t n m) :
    checked pr fuel attempts a (recipe u b d ok) h v bl dr =
      checked pr fuel attempts a u h v bl dr := by
  have eq : generate pr fuel attempts a (recipe u b d ok) h v bl dr =
      generate pr fuel attempts a u h v bl dr := by
    unfold generate WhirHonestProducerPair.br WhirHonestProducerPair.ks
    rw [(plans u b d ok).1,(plans u b d ok).2]
    rfl
  have guard : keep a (recipe u b d ok) = keep a u := by
    funext out
    have good : GoodPair a (recipe u b d ok) out = GoodPair a u out := by
      unfold GoodPair
      rw [(plans u b d ok).1,(plans u b d ok).2]
      rfl
    unfold keep
    by_cases yes : GoodPair a u out
    · rw [ite_eq_left (Eq.mpr good yes),ite_eq_left yes]
    · rw [ite_eq_right (fun h => yes (Eq.mp good h)),ite_eq_right yes]
  unfold checked
  rw [eq,guard]

theorem ready (w : World) : Ready pr fuel a w (recipe u b d ok) ↔ Ready pr fuel a w u := Iff.rfl

def Flat := u.base.left.reg.depth = 0 ∧ u.base.right.reg.depth = 0

variable {w : World} {obs : List Observation} {out : Pair s t n m}

theorem fits (flat : Flat u)
    (run : Run w (checked pr fuel attempts a u h v
      u.base.job.layout.plan.left u.base.job.layout.plan.right) out obs) :
    Fits u out.1.1 out.2.1 := by
  obtain ⟨bl,dr⟩ := WhirHonestChainPosition.pair pr fuel attempts a u h v _ _ run
  exact ⟨bl,dr,WhirHonestRechain.empty _ _ flat.1,WhirHonestRechain.empty _ _ flat.2⟩

theorem replay (bl : Chain s n m) (dr : Chain t n m)
    (run : Run w (checked pr fuel attempts a u h v bl dr) out obs)
    (fit : Fits u out.1.1 out.2.1) :
    let x := recipe u out.1.1 out.2.1 fit
    Run w (checked pr fuel attempts a x h v bl dr) (output x out.1.2 out.2.2) obs := by
  intro x
  unfold x
  rw [program]
  exact run

end
end FormalProof4FHE.HasteBoots.WhirHonestMatch

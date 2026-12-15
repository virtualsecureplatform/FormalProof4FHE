module
public import FormalProof4FHE.HasteBoots.WhirHonestParent

@[expose] public section
/-! Separate scalar and nonce conditions from descriptor and root agreement. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDraws
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirOtp (Memory)
open WhirForkVerifier (Wire stage inst)
open WhirAuxFork (Parent child)
open WhirAuxWire (multFrame crossFrame)
open WhirAuxBatch (linTag foldTag betaTag)
open WhirSharedSumcheck (etaTag)
open WhirSharedPath (suffix)
open WhirForkExecution (scalar)
open WhirMultiplicity (Lookup circuit publicData)
open WhirHonestWire (wire)
open WhirGoldFour (K)
open WhirHonestMasked (generate update counted count)
open WhirHonestPrepare (Roots prepared)
open WhirHonestPrefix (follow begin_eq final_draw)
open WhirGroundQueries (answer)
noncomputable section

variable {n m k : ℕ} [NeZero k] (pr ctx : Digest) (spec : Parent → Lookup n m k)
    (p : Parent) (a b d : Memory) (seed : Wire k) (fuel : ℕ)
    (w : World) (omega : K) (v : ℕ → K)

def Samples :=
  let l := spec p
  let pub := publicData ctx spec
  ∃ lin, answer (scalar pr fuel linTag ((child pr p w).input ++ multFrame l.claims)) w = some lin ∧
  ∃ checked, answer (WhirHonestGate.generate pr fuel (circuit l) a lin.2 lin.1) w = some checked ∧
  ∃ fold, answer (scalar pr fuel foldTag checked.1) w = some fold ∧
  let t := checked.2
  let f := wire l a b d lin.2 t.rs t.rho t.zs fold.2 seed
  ∃ beta, answer (scalar pr fuel betaTag (fold.1 ++ crossFrame f.cross)) w = some beta ∧
  let data := stage pub p f t lin.2 fold.2
  let out := wire l a b d lin.2 t.rs t.rho t.zs fold.2 (update ctx seed w omega v data beta.2)
  ¬ WhirGateFailure.Exhausted pr fuel w etaTag
      (beta.1 ++ suffix (inst pub p out data beta.2))

theorem split :
    WhirHonestCompletion.Ready pr ctx spec p a b d seed fuel w omega v ↔
      Samples pr ctx spec p a b d seed fuel w omega v ∧
      (∃ tab, WhirGroupSlots.Accepted seed.groups tab) ∧
        Roots w seed.groups (WhirForkCache.commits ctx p) := by
  constructor
  · rintro ⟨lin,h1,checked,h2,fold,h3,beta,h4,tab,⟨ok,roots⟩,eta⟩
    exact ⟨⟨lin,h1,checked,h2,fold,h3,beta,h4,eta⟩,⟨tab,ok⟩,roots⟩
  · rintro ⟨⟨lin,h1,checked,h2,fold,h3,beta,h4,eta⟩,⟨tab,ok⟩,roots⟩
    exact ⟨lin,h1,checked,h2,fold,h3,beta,h4,tab,⟨ok,roots⟩,eta⟩

open WhirOodBinding (Auxiliary)
open WhirHonestChain (Nonces)
open WhirLogSelection (Case)
open WhirHonestProver (throughEta start)
open WhirHonestLayout (Layout)
open WhirHonestParent (parent Clean)
open WhirHonestCompletion (Available)

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (c : Case) (ns : Nonces)

def Draws (s : Wire c.k) :=
  let _ := c.nz
  Samples c.d c.ctx (WhirHonestCompiled.spec c) p a b d s c.fuel w aux.first.w v ∧
    ∀ fo, answer (throughEta aux w c p a b d s v) w = some fo →
      ¬ WhirHonestFailure.Rejected aux w (start c p a b d v fo.1 fo.2) ns

theorem available :
    let par := parent aux l w c p a b d
    let s := WhirHonestParent.seed aux l w c a b d
    Available par a b d w v aux c s ns ↔
      Draws par a b d w v aux c ns s ∧ Clean aux l w c a b d := by
  let _ := c.nz
  let par := parent aux l w c p a b d
  let s := WhirHonestParent.seed aux l w c a b d
  have eq : (∃ tab, WhirGroupSlots.Accepted s.groups tab) ↔ Clean aux l w c a b d :=
    WhirHonestLayout.filled l w c.ctx
      (WhirHonestSource.blocks aux.first.w (WhirHonestParent.input aux l w c a b d) aux.first.half)
  have roots : Roots w s.groups (WhirForkCache.commits c.ctx par) :=
    WhirHonestGroups.roots w c.ctx p _
  constructor
  · rintro ⟨ready,rest⟩
    obtain ⟨samples,h,_⟩ := (split ..).mp ready
    exact ⟨⟨samples,rest⟩,eq.mp h⟩
  · rintro ⟨⟨samples,rest⟩,ok⟩
    exact ⟨(split ..).mpr ⟨samples,eq.mpr ok,roots⟩,rest⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestDraws

module
public import FormalProof4FHE.HasteBoots.WhirHonestMainFixed

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestMainChecks
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirStageReader (Spec)
open WhirMainInner (Readers schedule)
open WhirMainProbe (cfg)
open WhirProbeChain (Chain)
open WhirProbeBack (connect terminal)
open WhirMerkleCache (cache)
open WhirVeilOffsets (tailEnd Sound)
open WhirHonestMainFixed (unique veil)
noncomputable section

variable {S R : Type} {g p m : ℕ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (ctx pr : Digest) (grind : g = 17 ∨ g = 18)
    (base : Readers S R q) (spec : Spec p m)

def Checks (u : World) :=
  WhirProbeSchedule.Checks step start ctx pr grind base spec u ∧
  WhirProbeRound.Checks step start pr ctx grind base spec u

def remaining (q : ℕ) := WhirProbeSchedule.price q + WhirProbeRound.total q

def fixed (q : ℕ) := WhirProbeUnique.cost q + WhirVeilOffsets.cost q

theorem protect {p₀ r₀ : ℕ} (ref : Spec p₀ r₀) :
    ∃ e : Set World, law e ≤ fixed q ∧
      ∀ u ∉ e, ∀ {p m : ℕ} (spec : Spec p m), tailEnd pr spec = tailEnd pr ref →
        Sound pr spec step start q u ∧
        (Checks step start q ctx pr grind base spec u → ∀ v,
          let a := cfg step ctx pr grind base spec (cache step start q u)
          Chain step start q pr grind a u (WhirMainInner.node pr grind a v) → WhirMainInner.Inner v) := by
  obtain ⟨e,se,he⟩ := unique step start q pr ctx grind base
  obtain ⟨f,sf,hf⟩ := veil step start q pr ref
  refine ⟨e ∪ f,(measure_union_le _ _).trans (add_le_add se sf),?_⟩
  intro u out p m spec same
  refine ⟨hf u (fun h => out (.inr h)) spec same,?_⟩
  intro ok v a run
  obtain ⟨t1,t2,t3,t4⟩ := ok.1
  obtain ⟨o1,o2,o3⟩ := he u (fun h => out (.inl h)) spec
  obtain ⟨a1,g1,a2,g2,a3,g3,a4⟩ := ok.2
  obtain ⟨y,z,l,x1,x2,x3,x4⟩ := run
  let c := schedule pr grind a
  apply WhirMainInner.recover pr grind a v
  apply connect step start q c.first u rfl (fun _ => o1) t1 a1 g1 _ _ x1
  apply connect step start q c.second u rfl (fun _ => o2) t2 a2 g2 _ _ x2
  apply connect step start q (WhirMainChecks.third pr grind a) u rfl (fun _ => o3) t3 a3 g3 _ _ x3
  exact terminal step start q c.last c.pick u rfl t4 a4 _ x4

end
end FormalProof4FHE.HasteBoots.WhirHonestMainChecks

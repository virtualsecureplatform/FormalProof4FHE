module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldReader

@[expose] public section
/-! Localize the subspace argument to extensions of the chosen row prefix. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldRows
open WhirGoldFour (K)
open WhirSharedMachine (shared history)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirOtp (Memory)
open WhirAdaptiveMemory (Available cost)
open WhirAgreement WhirRowReplay
open WhirRowSearch (multiLabel)
open WhirHonestFoldReader (Reader Known)
open scoped Classical
noncomputable section

variable {S R X W I : Type} [AddCommGroup W] [Module K W]
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) {g : ℕ} (cfg : Config 15 2 13 106 g)
    (r : Reader pr X) (L : X → ℕ) (rows : X → Input → ℕ → Memory → W)
    (init : X → Input → Memory → W) (C : X → Input → I → Submodule K W)

theorem bound (E : ℕ) (line : ∀ x pre, Line (C x pre) E) :
    ∃ exc : Set World, law exc ≤ cost q E ∧
      ∀ u ∉ exc, ∀ x m (pre : Input) (t : Fin m → K) a, pre.length = L x →
        Known r u pre x → Available step start q pr ctx index cfg u pre a →
        Draws pr multiLabel (shared u) (history step q start u).2 m pre t →
        ¬ rowBad (C x pre) (init x pre a) (fun i => rows x pre i.val a) t := by
  obtain ⟨e,se,he⟩ := WhirHonestFoldReader.protect step start q pr ctx index cfg r
    multiLabel (by simp [WhirHonestStagePrefix.labels])
    (fun x => rebuild pr multiLabel (L x) (rows x) (init x)) (fun _ _ _ => replay _ _ _ _ _ _ _ _)
    (fun _ _ _ _ => untouched _ _ _ _ _ _ _ _ _ le_rfl _)
    (fun x key v a => fails (C x (key.take (L x))) (v a) (row pr multiLabel (L x) (rows x) key a))
    E (fun _ _ _ _ => line _ _ _ _)
  refine ⟨e,se,?_⟩
  intro u out x m pre t a len known avail draws
  let localC := fun key => if key = pre then C x pre else fun _ => (⊤ : Submodule K W)
  have clean : WhirAdaptiveRows.Clean step start q pr ctx index cfg multiLabel (L x)
      (rows x) (init x) localC u := by
    intro key post z done v stable mem present
    by_cases same : key.take (L x) = pre
    · have sub : pre <+: key := same ▸ List.take_prefix _ _
      simp only [localC,same,ite_true]
      have safe := he u out pre x known key post z sub done v stable mem present
      rw [same] at safe
      exact safe
    · simp [localC,same,fails]
  have idx : WhirRowReplay.index pr multiLabel (L x) pre = 0 := by simp [WhirRowReplay.index,len]
  have eq : pre.take (L x) = pre := by rw [← len,List.take_length]
  have h := WhirAdaptiveRows.propagate step start q pr ctx index cfg multiLabel (L x)
    (rows x) (init x) localC clean m pre t (init x pre) len.ge avail
    ⟨0,fun f _ => by rw [rebuild,idx,acc]; rfl⟩ draws
  simpa only [slice,idx,eq,zero_add,localC,ite_true] using h

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldRows

module
public import FormalProof4FHE.HasteBoots.WhirHonestFoldReader

@[expose] public section
/-! Both DEEP challenges use one selected test family. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestFoldDeep
open WhirGoldFour (K)
open WhirSharedMachine (shared history)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirOtp (Memory)
open WhirAdaptiveMemory (Available cost extend)
open WhirAgreement WhirRowReplay WhirGamma WhirRowSearch
open WhirCandidateLedger (Candidates Candidate)
open WhirHonestFoldReader (Reader Known protect)
open scoped Classical
noncomputable section

variable {S R X W : Type} [AddCommGroup W] [Module K W]
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) {sz : ℕ} (cfg : Config 15 2 13 106 sz)
    (r : Reader pr X) (L : X → ℕ) (m : ℕ) (rows : X → Input → ℕ → Memory → W)
    (init : X → Input → Memory → W)
    (list : X → Input → W → Candidates) (a b c : X → Input → W → Candidate → K)

theorem two :
    ∃ exc : Set World, law exc ≤ cost q (2^36) + cost q (2^36) ∧
      ∀ u ∉ exc, ∀ x (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
        pre.length = L x → Known r u pre x →
        chain pr multiLabel (shared u) (history step q start u).2 last m pre t →
        completed pr firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed pr secondTag post final h (shared u) (history step q start u).2 →
        ∀ mem, Available step start q pr ctx index cfg u pre mem →
        let v := init x pre mem + mix (fun j : Fin m => rows x pre j.val mem) t
        let key := last ++ suffix
        ∀ p, (list x key v).accepts p →
          a x key v p + g*b x key v p + h*c x key v p = 0 →
          a x key v p = 0 ∧ b x key v p = 0 ∧ c x key v p = 0 := by
  obtain ⟨ex1,s1,ok1⟩ := protect step start q pr ctx index cfg r firstTag
    (by simp [WhirHonestStagePrefix.labels])
    (fun x => folded pr multiLabel (L x) m (rows x) (init x))
    (fun _ _ _ => replay _ _ _ _ _ _ _ _)
    (fun x f pre u => folded_safe pr multiLabel (L x) m (rows x) (init x) f pre _ (by rw [key_length]; omega) u)
    (fun x pre v mem => firstBad (list x) (a x) (b x) pre (v mem)) (2^36)
    (fun _ _ _ _ => WhirGamma.count _ _ _)
  obtain ⟨ex2,s2,ok2⟩ := protect step start q pr ctx index cfg r secondTag
    (by simp [WhirHonestStagePrefix.labels])
    (fun x => second pr multiLabel (L x) m (rows x) (init x))
    (fun x => second_replay pr multiLabel (L x) m (rows x) (init x))
    (fun x => second_safe pr multiLabel (L x) m (rows x) (init x))
    (fun x post vg mem => secondBad pr (list x) (a x) (b x) (c x) post (vg.1 mem,vg.2))
    (2^36) (fun _ _ _ _ => WhirGamma.count _ _ _)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out x pre last suffix post final t g h len known runs d1 d2 mem avail v key p hp eq
  obtain ⟨old,stable⟩ := folded_eq pr multiLabel (L x) m (rows x) (init x) len runs suffix
  let V := init x pre + mix (fun j : Fin m => rows x pre j.val) t
  have eval : V mem = v := by
    simp only [V,v,mix,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  have sub : pre <+: key := by rw [← old]; exact List.take_prefix _ _
  have ext : key <+: post := by
    obtain ⟨f,st,done,_⟩ := d1
    unfold key
    rw [← (extension pr firstTag done).2]
    exact List.take_prefix _ _
  have av := extend step start q pr ctx index cfg avail sub
  obtain ⟨prev,both⟩ := second_eq pr multiLabel (L x) m (rows x) (init x) d1 stable
  have good2 := ok2 u (fun he => out (Or.inr he)) pre x known post final h (sub.trans ext) d2 (V,g) both
    mem (extend step start q pr ctx index cfg av ext)
  have hc : c x key v p = 0 := by
    by_contra ne
    apply good2
    simp only [secondBad,prev,eval]
    exact ⟨p,hp,ne,eq⟩
  rw [hc,mul_zero,add_zero] at eq
  have hb : b x key v p = 0 := by
    by_contra ne
    have h1 := ok1 u (fun he => out (Or.inl he)) pre x known key post g sub d1 V stable mem av
    rw [eval] at h1
    exact h1 ⟨p,hp,ne,eq⟩
  rw [hb,mul_zero,add_zero] at eq
  exact ⟨eq,hb,hc⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestFoldDeep

module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveMemory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveGamma
open WhirGoldFour (K)
open WhirDeltaParent (Parent Observed child lookup cached child_header quoted decoded key read)
open WhirCacheAgreement (Commitments All Protected oldAt)
open WhirSharedMachine (shared history)
open WhirMerkleCache (cache protectedSet protected_card)
open WhirMultiProof (Cache)
open WhirBatchBridge (Data Mask table packet base_same)
open WhirPriorScalars (Request View rate)
open WhirEtaBase (Extraction)
open WhirOodBinding (Config)
open NativeRootMessage (Digest)
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open ObservationReplay
open WhirPriorScalars (scan scan_safe scan_replay)
open WhirRowSearch (streamKey)
open scoped Classical
noncomputable section

open WhirSeedOrder (Ordered)
open WhirStoppedCache (frozenCache)
open WhirDeltaTransfer (roots)
open WhirGkrTrials (Test Listed)
open WhirCandidateLedger (Slot)
open WhirLedgerCandidates (memory)

open WhirOtp (Memory)
open WhirGamma (completed)

variable {S R V : Type} (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (pr ctx : Digest) (index : ℕ) {g : ℕ} (cfg : Config 15 2 13 106 g)

open WhirAdaptiveMemory WhirAgreement WhirRowReplay
open WhirGamma WhirRowSearch
open WhirCandidateLedger (Candidates Candidate)
variable {W : Type} [AddCommGroup W] [Module K W]
    (tag : Input) (L m : ℕ) (rows : Input → ℕ → Memory → W) (init : Input → Memory → W)

variable (list : Input → W → Candidates) (a b c : Input → W → Candidate → K)

/-- Either an incorrect second DEEP value cancels at the second
challenge, or an incorrect first value cancels at the first one. -/
theorem two :
    ∃ exc : Set World, law exc ≤ cost q (2^36) + cost q (2^36) ∧
      ∀ u ∉ exc, ∀ (pre last suffix post final : Input) (t : Fin m → K) (g h : K),
        pre.length = L →
        chain pr tag (shared u) (history step q start u).2 last m pre t →
        completed pr firstTag (last ++ suffix) post g (shared u) (history step q start u).2 →
        completed pr secondTag post final h (shared u) (history step q start u).2 →
        ∀ mem, Available step start q pr ctx index cfg u pre mem →
        let v := init pre mem + mix (fun j : Fin m => rows pre j.val mem) t
        let key := last ++ suffix
        ∀ p, (list key v).accepts p →
          a key v p + g*b key v p + h*c key v p = 0 →
          a key v p = 0 ∧ b key v p = 0 ∧ c key v p = 0 := by
  obtain ⟨ex1,s1,ok1⟩ := WhirAdaptiveMemory.protect step start q pr ctx index cfg firstTag (folded pr tag L m rows init)
    (fun _ _ => replay _ _ _ _ _ _ _ _)
    (fun f pre u => folded_safe pr tag L m rows init f pre _ (by rw [key_length]; omega) u)
    (fun pre v mem => firstBad list a b pre (v mem)) (2^36) (fun _ _ _ => WhirGamma.count _ _ _)
  obtain ⟨ex2,s2,ok2⟩ := WhirAdaptiveMemory.protect step start q pr ctx index cfg secondTag (second pr tag L m rows init)
    (second_replay pr tag L m rows init) (second_safe pr tag L m rows init)
    (fun post vg mem => secondBad pr list a b c post (vg.1 mem,vg.2)) (2^36) (fun _ _ _ => WhirGamma.count _ _ _)
  refine ⟨ex1 ∪ ex2,(measure_union_le _ _).trans (add_le_add s1 s2),?_⟩
  intro u out pre last suffix post final t g h len runs d1 d2 mem avail v key p hp eq
  obtain ⟨old,stable⟩ := folded_eq pr tag L m rows init len runs suffix
  let V := init pre + mix (fun j : Fin m => rows pre j.val) t
  have eval : V mem = v := by
    simp only [V,v,mix,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Finset.sum_apply,Pi.smul_apply]
  have sub : pre <+: key := by rw [← old]; exact List.take_prefix _ _
  have ext : key <+: post := by
    obtain ⟨f,st,done,_⟩ := d1
    unfold key
    rw [← (extension pr firstTag done).2]
    exact List.take_prefix _ _
  have av := extend step start q pr ctx index cfg avail sub
  obtain ⟨prev,both⟩ := second_eq pr tag L m rows init d1 stable
  have good2 := ok2 u (fun he => out (Or.inr he)) post final h d2 (V,g) both
    mem (extend step start q pr ctx index cfg av ext)
  have hc : c key v p = 0 := by
    by_contra ne
    apply good2
    simp only [secondBad,prev,eval]
    exact ⟨p,hp,ne,eq⟩
  rw [hc,mul_zero,add_zero] at eq
  have hb : b key v p = 0 := by
    by_contra ne
    have h1 := ok1 u (fun he => out (Or.inl he)) key post g d1 V stable mem av
    rw [eval] at h1
    exact h1 ⟨p,hp,ne,eq⟩
  rw [hb,mul_zero,add_zero] at eq
  exact ⟨eq,hb,hc⟩

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveGamma

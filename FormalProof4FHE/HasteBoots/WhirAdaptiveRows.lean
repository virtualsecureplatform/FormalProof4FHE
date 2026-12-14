module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveMemory

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveRows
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
variable {W I : Type} [AddCommGroup W] [Module K W]
    (tag : Input) (L : ℕ) (rows : Input → ℕ → Memory → W) (init : Input → Memory → W)
    (C : Input → I → Submodule K W)

def Clean (u : World) :=
  ∀ pre post z, completed pr tag pre post z (shared u) (history step q start u).2 →
    ∀ v, (∃ n, ∀ f ≥ n, (rebuild pr tag L rows init f pre u).run.1 = v) →
    ∀ a, Available step start q pr ctx index cfg u pre a →
      ¬ fails (C (pre.take L)) (v a) (row pr tag L rows pre a) z

theorem propagate {u : World} {a : Memory}
    (ok : Clean step start q pr ctx index cfg tag L rows init C u)
    (m : ℕ) (pre : Input) (t : Fin m → K) (v : Memory → W)
    (len : L ≤ pre.length) (avail : Available step start q pr ctx index cfg u pre a)
    (stable : ∃ n, ∀ f ≥ n, (rebuild pr tag L rows init f pre u).run.1 = v)
    (draws : Draws pr tag (shared u) (history step q start u).2 m pre t) :
    ¬ rowBad (C (pre.take L)) (v a) (fun i => slice pr tag L rows pre m i a) t := by
  induction m generalizing pre v with
  | zero =>
    rintro ⟨i,hit,miss⟩
    simp [mix] at hit
    simp [hit] at miss
  | succ m ih =>
    rw [Draws] at draws
    obtain ⟨f,st,post,done,hz,logs,rest⟩ := draws
    obtain ⟨inc,short,_⟩ := next pr tag L rows init f len le_rfl done
    obtain ⟨size,take⟩ := extension pr tag done
    have pref : pre <+: post := take ▸ List.take_prefix pre.length post
    let w := v + t 0 • row pr tag L rows pre
    have nextStable : ∃ n, ∀ F ≥ n, (rebuild pr tag L rows init F post u).run.1 = w := by
      obtain ⟨n,hn⟩ := stable
      refine ⟨max f n,fun F hF => ?_⟩
      obtain ⟨hf,hn'⟩ := max_le_iff.mp hF
      rw [(next pr tag L rows init F len hf done).2.2,hn F hn']
      unfold w
      rw [hz]
    have tailGood := ih post (Fin.tail t) w (by omega)
      (extend step start q pr ctx index cfg avail pref) nextStable rest
    rw [short] at tailGood
    let ys := fun i => slice pr tag L rows pre (m+1) i a
    have eq : Fin.tail ys = fun i => slice pr tag L rows post m i a := by
      funext j
      change rows (pre.take L) (WhirRowReplay.index pr tag L pre + j.succ.val) a = _
      rw [slice,inc,short,Fin.val_succ,show WhirRowReplay.index pr tag L pre + 1 + j.val =
        WhirRowReplay.index pr tag L pre + (j.val+1) by omega]
    rw [← eq] at tailGood
    rintro ⟨i,hit,miss⟩
    have combine : v a + mix ys t = w a + mix (Fin.tail ys) (Fin.tail t) := by
      simp only [mix,LinearMap.coe_mk,AddHom.coe_mk]
      rw [Fin.sum_univ_succ,← add_assoc]
      rfl
    change v a + mix ys t ∈ _ at hit
    rw [combine] at hit
    have each : ∀ j, Fin.tail ys j ∈ C (pre.take L) i :=
      fun j => Classical.byContradiction fun ne => tailGood ⟨i,hit,.inr ⟨j,ne⟩⟩
    have acc := (C (pre.take L) i).sub_mem hit (combination _ _ (Fin.tail t) each)
    rw [add_sub_cancel_right] at acc
    apply ok pre post (t 0) ⟨f,st,done,hz,logs⟩ v stable a avail
    refine ⟨i,acc,?_⟩
    intro head
    rcases miss with ha|⟨j,hj⟩
    · apply ha
      change v a + t 0 • row pr tag L rows pre a ∈ _ at acc
      simpa only [add_sub_cancel_right] using (C (pre.take L) i).sub_mem acc
        ((C (pre.take L) i).smul_mem (t 0) head)
    · apply hj
      exact Fin.cases head each j

theorem bound (E : ℕ) (line : ∀ pre, Line (C pre) E) :
    ∃ exc : Set World, law exc ≤ cost q E ∧
      ∀ u ∉ exc, ∀ m (pre : Input) (t : Fin m → K) a, pre.length = L →
        Available step start q pr ctx index cfg u pre a →
        Draws pr tag (shared u) (history step q start u).2 m pre t →
        ¬ rowBad (C pre) (init pre a) (fun i => rows pre i.val a) t := by
  obtain ⟨exc,sz,good⟩ := WhirAdaptiveMemory.protect step start q pr ctx index cfg tag
    (rebuild pr tag L rows init) (fun _ _ => replay _ _ _ _ _ _ _ _)
    (fun _ _ _ => untouched _ _ _ _ _ _ _ _ _ le_rfl _)
    (fun pre v a => fails (C (pre.take L)) (v a) (row pr tag L rows pre a)) E
    (fun _ _ _ => line _ _ _)
  refine ⟨exc,sz,?_⟩
  intro u out m pre t a len avail draws
  have idx : WhirRowReplay.index pr tag L pre = 0 := by simp [WhirRowReplay.index,len]
  have eq : pre.take L = pre := by rw [← len,List.take_length]
  have h := propagate step start q pr ctx index cfg tag L rows init C (good u out) m pre t
    (init pre) len.ge avail ⟨0,fun f _ => by rw [rebuild,idx,acc]; rfl⟩ draws
  simpa only [slice,idx,eq,zero_add] using h

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveRows

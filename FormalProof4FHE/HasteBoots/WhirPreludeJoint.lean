module
public import FormalProof4FHE.HasteBoots.WhirPreludeObserved
public import FormalProof4FHE.HasteBoots.WhirCausalVerifier

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPreludeJoint
open WhirAuxFork (Parent)
open scoped Classical
noncomputable section
open MeasureTheory InputIndexedOracle NativeTranscript
open WhirLiftFreeze (Source)
open WhirLookupRegistration (Setup Prelude)
open WhirLiftTerminal (jobs)
open WhirTerminalMachine (design)
open WhirGkrCircuit (registered)
open NativeRootMessage (Digest)
open WhirSharedMachine (history shared)
open WhirMultiplicity (publicData)
open WhirCacheAgreement (oldAt)
open WhirMachineTransfer (original)
open WhirPreludeObserved (guardMode loss)
open WhirCausalVerifier (Joint budget numeric program tail Report RoundReport)
open WhirPrefixCongruence (done logs frozen cache_same)
open OracleProgram (run)
variable {br ks : Setup} {n m k gl gr rl rr h t b f : ℕ}
variable (pow18 : Bool) (pr : Digest) [NeZero k] (q fuel : ℕ)
variable {index : ℕ} (attempts : ℕ) (mode : Prelude br ks index k)
    (stages : Parent → WhirLiftTerminal.Stage br ks n m k) (ctx : Digest)

variable (left : Source br gl rl h t b f) (right : Source ks gr rr h t b f)

theorem guarded (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts (guardMode pr fuel attempts mode (jobs stages)) stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) :=
  WhirCausalVerifier.logged pow18 pr q fuel attempts _ stages ctx left right
    (WhirPreludeObserved.logged pr fuel attempts mode (jobs stages)) hq

/-- Separate the base exception from missing evidence so other checks
on the same history can share a single loss event. -/
theorem localized (hq : q ≤ 2^46) :
    let prog := program pow18 pr q fuel attempts mode stages ctx
    ∃ e : Set World, law e ≤ budget q n gl gr b f (if pow18 then 18 else 17) ∧
      ∀ w ∉ e, WhirPreludeTrace.Good pr fuel attempts mode (jobs stages) w →
        ∀ a p o, (history (WhirRepresentative.step k) q prog w).1 = .inr (some (a,p,o)) →
          Report (index := index) pow18 pr q fuel attempts stages ctx left right prog w a p o ∧
          RoundReport pow18 pr q fuel stages ctx prog w a p o := by
  obtain ⟨e,sz,good⟩ := guarded pow18 pr q fuel attempts mode stages ctx left right hq
  let pub := publicData ctx (registered (design (jobs stages)))
  let after := tail pow18 pr q fuel stages ctx
  let prog := program pow18 pr q fuel attempts mode stages ctx
  refine ⟨e,sz,?_⟩
  intro w outside ok a p o completed
  let checked := original pr fuel attempts (guardMode pr fuel attempts mode (jobs stages))
    (jobs stages) pub after
  have eq : (run checked (shared w)).run = (run prog (shared w)).run :=
    WhirPreludeObserved.same pr fuel attempts mode (jobs stages) pub after ok
  have hit : (history (WhirRepresentative.step k) q checked w).1 = .inr (some (a,p,o)) := by
    rw [done,eq]
    exact (done q _).mp completed
  obtain ⟨got,chain⟩ := good w outside a p o hit
  change Report (index := index) pow18 pr q fuel attempts stages ctx left right checked w a p o at got
  change RoundReport pow18 pr q fuel stages ctx checked w a p o at chain
  have he : (run checked (shared w)).run.2 = (run prog (shared w)).run.2 := congrArg Prod.snd eq
  refine ⟨?_,?_⟩
  · dsimp only [Report] at got ⊢
    unfold oldAt at got
    rw [frozen q he] at got
    simp only [WhirLiftFreeze.Result,WhirGkrBooks.Located,
      WhirDeltaParent.Observed,logs q he,cache_same q he] at got ⊢
    exact got
  · dsimp only [RoundReport] at chain ⊢
    rw [cache_same q he] at chain
    exact chain

/-- The unmodified pipeline only incurs extra loss on accepted runs
where the local prelude check fails. -/
theorem unchanged (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17) +
        law (loss pr fuel attempts mode (jobs stages) q
          (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx))) := by
  obtain ⟨e,sz,good⟩ := localized pow18 pr q fuel attempts mode stages ctx left right hq
  let pub := publicData ctx (registered (design (jobs stages)))
  let after := tail pow18 pr q fuel stages ctx
  let bad := loss pr fuel attempts mode (jobs stages) q pub after
  refine ⟨e ∪ bad,(measure_union_le _ _).trans (add_le_add sz le_rfl),?_⟩
  intro w outside a p o completed
  have ok : WhirPreludeTrace.Good pr fuel attempts mode (jobs stages) w :=
    by_contra fun fail => outside (.inr ⟨⟨_,completed⟩,fail⟩)
  exact good w (fun hx => outside (.inl hx)) ok a p o completed

theorem certified (cert : WhirPreludeObserved.Certificate pr fuel attempts mode (jobs stages))
    (hq : q ≤ 2^46) :
    Joint pow18 pr q fuel attempts mode stages ctx left right
      (budget q n gl gr b f (if pow18 then 18 else 17)) := by
  have ok := unchanged pow18 pr q fuel attempts mode stages ctx left right hq
  rw [WhirPreludeObserved.no_loss _ _ _ _ _ _ _ _ cert,measure_empty,add_zero] at ok
  exact ok

theorem guardedBound (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    Joint pow18 pr q fuel attempts
      (guardMode pr fuel attempts mode (jobs stages)) stages ctx l r (1 / 2^81) := by
  obtain ⟨e,sz,ok⟩ := guarded pow18 pr q fuel attempts mode stages ctx l r hq
  exact ⟨e,sz.trans (numeric q _ (by cases pow18 <;> decide) hq hn hl hr),ok⟩

theorem unchangedBound (l : Source br gl rl 18 228 19 1) (r : Source ks gr rr 18 228 19 1)
    (hq : q ≤ 2^46) (hn : q * n ≤ 2^140) (hl : gl ≤ 2^64) (hr : gr ≤ 2^64) :
    Joint pow18 pr q fuel attempts mode stages ctx l r
      (1 / 2^81 + law (loss pr fuel attempts mode (jobs stages) q
        (publicData ctx (registered (design (jobs stages)))) (tail pow18 pr q fuel stages ctx))) := by
  obtain ⟨e,sz,ok⟩ := unchanged pow18 pr q fuel attempts mode stages ctx l r hq
  exact ⟨e,sz.trans (add_le_add (numeric q _ (by cases pow18 <;> decide) hq hn hl hr) le_rfl),ok⟩

end
end FormalProof4FHE.HasteBoots.WhirPreludeJoint

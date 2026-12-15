module
public import FormalProof4FHE.HasteBoots.WhirSeededNonce

@[expose] public section
/-! Relate the framed seed and nonce miner to the selector on the
same oracle tape. Stopping early can only discard a first winner. -/
namespace FormalProof4FHE.HasteBoots.WhirMinedCase
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirGroundQueries (answer mine find nonce)
open WhirJointQueries (Seed Nonce seedPhase)
open WhirLogSelection (Trace Case)
open WhirNonceSelector (step selected)
open WhirSeededNonce (prepare setup cutoff)
open WhirLifetimeSearch (output)
open WhirSharedMachine (shared)
open WhirPowRetries (cycle)
open WhirMachinePrefixes (powPass)
open scoped Classical
noncomputable section

theorem same (b : ℕ) (s : Seed) (f : ℕ → Case) (q i : ℕ) (w : World) (c : Case) :
    output (step b (cycle s) (fun j => f (nonce j).val)) (.inl i) q w = .inr c ↔
      ∃ n : Nonce, answer (find b s q i) w = some n ∧ f n.val = c := by
  induction q generalizing i with
  | zero =>
    rw [show output (step b (cycle s) (fun j => f (nonce j).val)) (.inl i) 0 w = .inl (.inl i) from rfl,
      show answer (find b s 0 i) w = none from rfl]
    simp
  | succ q ih =>
    let d := sha512 (shared w) (cycle s i)
    change output (step b (cycle s) (fun j => f (nonce j).val))
      (if powPass (2^(24-b)) d then .inr i else .inl (i+1)) q w = .inr c ↔
      ∃ n : Nonce, answer (if powPass (2^(24-b)) d then .pure (some (nonce i))
        else find b s q (i+1)) w = some n ∧ f n.val = c
    by_cases pass : powPass (2^(24-b)) d
    · have done : output (step b (cycle s) (fun j => f (nonce j).val)) (.inr i) q w = .inr (f (nonce i).val) := by
        cases q <;> rfl
      simp only [ite_eq_left pass,done,Sum.inr.injEq,
        show answer (.pure (some (nonce i))) w = some (nonce i) from rfl,
        Option.some.injEq,exists_eq_left']
    · simp only [ite_eq_right pass]
      exact ih (i+1)

theorem returned (b : ℕ) (s : Seed) (f : ℕ → Case) (q : ℕ) (w : World) (c : Case) :
    output (step b (cycle s) f) (.inl 0) q w = .inr c ↔
      ∃ n : Nonce, answer (find b s q 0) w = some n ∧ f n.val = c := by
  rw [← same b s f q 0 w c,selected,selected]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply and_congr_left
  intro h
  have val : (nonce i).val = i :=
    Nat.mod_eq_of_lt (WhirNonceSelector.early _ _ (WhirNonceSelector.wrap s) h)
  rw [val]

variable {A : Type} (p : OracleProgram.Program A) (tr : A → Transcript)
    (mode : A → Seed → Bool) (pick : A → Seed → ℕ → Case)

def failed (fuel : World → ℕ) : Set World := {w |
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  ∃ n : Nonce, (answer (mine b (tr a) (fuel w)) w).2 = some n ∧
    ∃ m, ¬ ((pick a s n.val).withMode m).Certified w}

theorem subset (fuel : World → ℕ) :
    failed p tr mode pick fuel ⊆ WhirSeededNonce.uncertified p tr mode pick := by
  intro w
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  rintro ⟨n,h,bad⟩
  change (answer (mine b (tr a) (fuel w)) w).2 = some n at h
  rw [WhirGroundQueries.answer_eq] at h
  exact ⟨fuel w,pick a s n.val,(returned b s (pick a s) (fuel w) w _).mpr ⟨n,h,rfl⟩,bad⟩

theorem full :
    failed p tr mode pick (fun _ => 2^64) = WhirSeededNonce.uncertified p tr mode pick := by
  refine Set.Subset.antisymm (subset _ _ _ _ _) ?_
  rintro w ⟨q,c,out,bad⟩
  let a := answer p w
  let s := (seedPhase (tr a) w).run.1
  let b := if mode a s then 18 else 17
  obtain ⟨i,_,eq,h⟩ := (selected b (cycle s) (pick a s) q w c).mp out
  have win := (selected b (cycle s) (pick a s) (2^64) w c).mpr
    ⟨i,WhirNonceSelector.early _ _ (WhirNonceSelector.wrap s) h,eq,h⟩
  obtain ⟨n,m,e⟩ := (returned b s (pick a s) (2^64) w _).mp win
  refine ⟨n,?_,e.symm ▸ bad⟩
  change (answer (mine b (tr a) (2^64)) w).2 = some n
  rw [WhirGroundQueries.answer_eq]
  exact m

theorem exact :
    law (failed p tr mode pick (fun _ => 2^64)) =
      WhirAdaptiveNonce.lower (prepare p tr) (setup mode pick) (fun _ => 2^64) := by
  rw [full,WhirSeededNonce.exact]

theorem risk (fuel : World → ℕ)
    (ok : WhirAdaptiveNonceBudget.budget (prepare p tr) (setup mode pick)
      (cutoff (prepare p tr) (setup mode pick) 240) ≤ 4088 / 2^92) :
    law (failed p tr mode pick fuel) ≤ 1 / 2^80 :=
  (measure_mono (subset p tr mode pick fuel)).trans (WhirSeededNonce.risk _ _ _ _ ok)

/-- Retry limits computed from the preparation log give an exact
finite result. There is no late-winner term for a capped miner. -/
def attempts (q : Trace → ℕ) (w : World) :=
  min (q (WhirLifetimeSearch.path (prepare p tr) w)) (2^64)

theorem prefix_exact (q : Trace → ℕ) :
    law (failed p tr mode pick (attempts p tr q)) =
      WhirAdaptiveNonce.lower (prepare p tr) (setup mode pick) q := by
  let u := prepare p tr
  rw [WhirAdaptiveSearch.partition u]
  apply Finset.sum_congr rfl
  intro l hl
  let k := min (q l) (2^64)
  rw [← WhirAdaptiveNonce.branch hl _ (min_le_right _ _)]
  apply congrArg law
  ext w
  simp only [Set.mem_inter_iff]
  apply and_congr_right
  intro hw
  have len : attempts p tr q w = k := by
    unfold attempts
    rw [(WhirLifetimeSearch.on_path u l hl w).mp hw]
  have prep : WhirLogSelection.chosen u l =
      (answer p w,(seedPhase (tr (answer p w)) w).run.1) :=
    (WhirLogSelection.fixed u l hl w hw).symm.trans (WhirSeededNonce.prepared p tr w)
  change w ∈ failed p tr mode pick (attempts p tr q) ↔
    w ∈ WhirCertificateInterval.failed (setup mode pick (WhirLogSelection.chosen u l)).machine
      (.inl 0) k
  rw [prep]
  let x := answer p w
  let s := (seedPhase (tr x) w).run.1
  let b := if mode x s then 18 else 17
  change (∃ n : Nonce, (answer (mine b (tr x) (attempts p tr q w)) w).2 = some n ∧
    ∃ m, ¬ ((pick x s n.val).withMode m).Certified w) ↔
    ∃ c, output (step b (cycle s) (pick x s)) (.inl 0) k w = .inr c ∧
      w ∈ WhirCompactSelection.event c
  rw [len,WhirGroundQueries.answer_eq]
  constructor
  · rintro ⟨n,h,bad⟩
    exact ⟨_,(returned b s (pick x s) k w _).mpr ⟨n,h,rfl⟩,
      (WhirCertificateEvent.wrappers _ _).mp bad⟩
  · rintro ⟨c,h,bad⟩
    obtain ⟨n,m,e⟩ := (returned b s (pick x s) k w c).mp h
    subst c
    exact ⟨n,m,(WhirCertificateEvent.wrappers _ _).mpr bad⟩

theorem prefix_risk (q : Trace → ℕ)
    (ok : WhirAdaptiveNonceBudget.budget (prepare p tr) (setup mode pick) q ≤ 1 / 2^80) :
    law (failed p tr mode pick (attempts p tr q)) ≤ 1 / 2^80 := by
  rw [prefix_exact]
  exact (WhirAdaptiveNonceBudget.bound _ _ q).trans ok

end
end FormalProof4FHE.HasteBoots.WhirMinedCase

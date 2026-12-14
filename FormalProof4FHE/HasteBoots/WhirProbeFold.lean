module
public import FormalProof4FHE.HasteBoots.WhirScalarRoots

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirProbeFold
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open NativeRootMessage (Digest)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirSharedMachine (shared history)
open WhirPriorScalars (View rate Ready Request)
open WhirScalarRoots (Reads price)
open WhirGoldFour (K)
open WhirAgreement WhirCosetEvaluation WhirFoldTransfer
open WhirClassicalRounds (Certificate)
open WhirSharedSumcheck (alphaTag)
open scoped Classical
noncomputable section

variable {S R : Type} {n N b k d E : ℕ} {agr : ℚ}
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ) (pr : Digest)
    (r : Cache → ℕ) (plan : (c : Cache) → Fin (r c) → Request)

def Limited {A : Type} (read : (c : Cache) → Input → View (r c) → A) (n : ℕ) :=
  ∀ pre, Reads n (fun c => WhirScalarRoots.value pr r plan read c pre)

variable (read : (c : Cache) → Input → View (r c) → Frame N)
theorem sequential (limited : Limited pr r plan read n) {I : Type} {C : I → Submodule K (Fin N → K)} (line : Line C E) :
    ∃ exc : Set World, law exc ≤ price q n + rate q E ∧
    ∀ u ∉ exc, ∀ h f α,
      Draws pr (plan (cache step start q u)) (read (cache step start q u)) u (WhirSharedMachine.history step q start u).2 h f α →
      α ∉ tensorBad C h f := by
  obtain ⟨exc,sz,good⟩ := WhirScalarRoots.charge step start q pr alphaTag r plan read limited
    (fun _ f => layerBad C (base f.2) (delta f.2)) E
    (fun _ _ => layer_bound line _ _)
  refine ⟨exc,sz,?_⟩
  intro u outside h
  induction h with
  | zero =>
    intro f α _ hit
    obtain ⟨i,hi,j,miss⟩ := (mem_filter.mp hit).2
    have eq : j = Fin.elim0 := by funext l; exact Fin.elim0 l
    rw [eq] at miss
    exact miss hi
  | succ h ih =>
    intro f α draws hit
    rw [Draws] at draws
    obtain ⟨pre,post,v,ready,same,done,rest⟩ := draws
    have clean := good u outside pre post _ done v ready
    rw [same] at clean
    exact ih _ _ rest (descend C f α hit clean)

theorem adaptive (read : (c : Cache) → Input → View (r c) → Frame (2^b))
    (limited : Limited pr r plan read n)
    (cert : Certificate (2^(b+k)) (2^(d+k)) agr) (check : WhirOrdinary.Checked cert)
    {w : K} (two : (2:K) ≠ 0) (width : b+k ≤ 64) (pos : 0 < b+k)
    (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ price q n + rate q ((2^(b+k))^2*2^32-1) ∧
    ∀ u ∉ exc, ∀ (v : Fin (2^b) → WhirCosetFold.Block K k) (α : Fin k → K),
      Draws pr (plan (cache step start q u)) (read (cache step start q u)) u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) v) α →
      ∀ target, cert.A ≤ (sample w d v α target).card * 2^k → close w d cert.A v α target := by
  have full : Function.Injective (domain w (b+k)) := by
    simpa using WhirCosetEvaluation.injective (b := b+k) (k := 0) (w := w) two width pos half
  have line := WhirOrdinary.gold_line cert _ full check.1 check.2.1 check.2.2.1 check.2.2.2
  have lo := (WhirClassicalRounds.numeric cert).1.1
  have ap : 0 < cert.A := lt_of_lt_of_le (by positivity) lo
  have bound := compressed width half full (WhirCosetEvaluation.injective two width pos half)
    (needed lo) ((blocks_iff ap).mp le_rfl) line
  obtain ⟨exc,sz,good⟩ := sequential step start q pr r plan read limited bound
  refine ⟨exc,sz,?_⟩
  intro u outside v α draws target hit
  exact recover_close (extract two width pos half (needed lo) v α
    (good u outside k _ _ draws) target ((blocks_iff ap).mpr hit)) hit



end
end FormalProof4FHE.HasteBoots.WhirProbeFold

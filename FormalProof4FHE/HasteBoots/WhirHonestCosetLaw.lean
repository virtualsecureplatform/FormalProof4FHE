module
public import FormalProof4FHE.HasteBoots.WhirHonestCosetSteps

@[expose] public section
/-! The agreement set may depend on the complete log before coset sampling.
Freshness gives the full with-replacement exponent even with adaptive mining. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCosetLaw
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirHonestRegistryPlacement (Within)
open WhirHonestFourRoots (Roots)
open WhirHonestLayout (Layout)
open WhirHonestCommitPlan (Fields)
open WhirOodBinding (Auxiliary)
open WhirHonestQueryState (State collectState)
open WhirSequentialQueries (Steps)
open WhirHonestCosetSteps (run fresh)
open WhirJointQueries (Seed Nonce queryInput)
open WhirLifetimeSearch (path on_path)
open WhirGroundQueries (answer)
open WhirGroundLaw (Draws draws)
open WhirMerkleCache (keys)
open WhirLogSelection (Trace chosen)
open WhirPriorQueries (accepted hit price transfer)
open WhirPartialQueries (fraction weight)
open WhirPreludeCases (tape)
open MeasureTheory OracleSpec OracleComp
open scoped Classical
noncomputable section

abbrev Result := (State × Transcript) × Seed × Option Nonce

def key (t : ℕ) (z : Result) := queryInput z.2.1 (z.2.2.getD 0) t

private theorem count {A : Type} (p : OracleProgram.Program A) (keep : A → Prop)
    (input : A → Input) (bits t : ℕ) (fits : bits ≤ 64)
    (good : Trace → A → Finset (Fin (2^bits))) (rate : ENNReal)
    (unused : ∀ w, input (answer p w) ∉ keys (path p w))
    (size : ∀ w, keep (answer p w) → fraction bits (good (path p w) (answer p w)) ≤ rate) :
    law (hit p keep input bits t good) ≤ law {w | keep (answer p w)} * rate^t := by
  apply transfer
  intro l hl
  obtain ⟨mem,yes⟩ := Finset.mem_filter.mp hl
  have eq : path p (tape l) = l := (on_path p l mem _).mp (fun _ _ => rfl)
  have small := size (tape l) yes
  have free := unused (tape l)
  rw [eq] at small free
  let x := input (chosen p l)
  let g := good l (chosen p l)
  have each (i : Fin t) : WhirPartialQueries.chance bits g l x i = fraction bits g := by
    apply WhirPartialQueries.fresh_chance _ _ _ _ fits
    exact fun _ _ m => free (WhirAdaptiveInputs.touched _ _ _ m)
  change weight bits g l x t ≤ _
  simp only [weight,each,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact pow_le_pow_left₀ zero_le small _

variable (u : Fixed) (recipes : Digest → InputPlan u) (space : ∀ r, Within u r (recipes r).base)
    {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (fields : Roots → Fields u.base.index u.base.k)

variable (steps : State → Steps) (protocol : State → Input) (profile : State → Digest)
    (difficulty fuel : State × Transcript → Seed → ℕ)

def prefixProgram : OracleProgram.Program Result :=
  run (collectState u recipes space aux l fields) steps protocol profile difficulty fuel

private theorem via (p : OracleProgram.Program State) (ok : WhirHonestNonceScope.Separated p)
    (t : ℕ) (w : World) :
    let r := run p steps protocol profile difficulty fuel
    key t (answer r w) ∉ keys (path r w) := by
  intro r
  unfold key
  exact fresh p steps protocol profile difficulty fuel ok w ((answer r w).2.2.getD 0) t

private theorem clear (t : ℕ) (w : World) :
    let p := prefixProgram u recipes space aux l fields steps protocol profile difficulty fuel
    key t (answer p w) ∉ keys (path p w) := by
  unfold prefixProgram
  exact via steps protocol profile difficulty fuel _
    (WhirHonestNonceState.domains u recipes space aux l fields) t w

attribute [local irreducible] prefixProgram

variable (bits t : ℕ)

theorem uniform (fits : bits ≤ 64) (keep : Result → Prop) (event : Draws bits t → Prop) :
    let p := prefixProgram u recipes space aux l fields steps protocol profile difficulty fuel
    let z := answer p
    law {w | keep (z w) ∧ event (draws bits t (z w).2.1 ((z w).2.2.getD 0) w)} =
      law {w | keep (z w)} * Pr{let d ← $ᵗ (Draws bits t)}[event d] := by
  intro p z
  exact WhirGroundLaw.post bits t p keep (fun a => a.2.1) (fun a => a.2.2.getD 0)
    fits event (clear u recipes space aux l fields steps protocol profile difficulty fuel t)

theorem agreement (fits : bits ≤ 64) (keep : Result → Prop)
    (good : Trace → Result → Finset (Fin (2^bits))) (rate : ENNReal) :
    let p := prefixProgram u recipes space aux l fields steps protocol profile difficulty fuel
    let z := answer p
    (∀ w, keep (z w) → fraction bits (good (path p w) (z w)) ≤ rate) →
    law {w | keep (z w) ∧ ∀ i, draws bits t (z w).2.1 ((z w).2.2.getD 0) w i ∈
      good (path p w) (z w)} ≤ law {w | keep (z w)} * rate^t := by
  intro p z small
  exact count p keep (key t) bits t fits good rate
    (clear u recipes space aux l fields steps protocol profile difficulty fuel t) small

end
end FormalProof4FHE.HasteBoots.WhirHonestCosetLaw

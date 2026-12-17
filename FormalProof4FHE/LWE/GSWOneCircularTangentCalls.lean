import FormalProof4FHE.LWE.GSWOneCircularTangentInitialFamily

/-! # Worst-case calls to the stored-key observer

Only an ask node can use the observer. Local computations may use
independent randomness, and their running time is outside this bound.
The index bounds depth along every sequence of samples and answers.
-/

open OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Calls
open BinaryGuessCheck Extrapolate

inductive Tree (V α : Type) : ℕ → Type 1 where
  | done {n} (P : ProbComp α) : Tree V α n
  | sample {n} {β : Type} (P : ProbComp β) (next : β → Tree V α n) : Tree V α n
  | ask {n} (v : V) (next : Bool → Tree V α n) : Tree V α (n+1)

variable {V α β : Type} {n m : ℕ}
abbrev Obs (V : Type) := V → ProbComp Bool

def Tree.run (D : Obs V) : {n : ℕ} → Tree V α n → ProbComp α
  | _, .done P => P
  | _, .sample P next => P >>= fun x ↦ (next x).run D
  | _, .ask v next => D v >>= fun b ↦ (next b).run D

def Uses (n : ℕ) (F : Obs V → ProbComp α) : Prop :=
  ∃ t : Tree V α n, ∀ D, t.run D = F D

theorem free (P : ProbComp α) : Uses (V := V) n (fun _ ↦ P) :=
  ⟨.done P, fun _ ↦ rfl⟩

theorem once (v : V) : Uses 1 (fun D : Obs V ↦ D v) := by
  refine ⟨.ask v (fun b ↦ .done (pure b)), fun D ↦ ?_⟩
  simp [Tree.run]

theorem sample (P : ProbComp β) (G : Obs V → β → ProbComp α)
    (hg : ∀ x, Uses n (fun D ↦ G D x)) :
    Uses n (fun D ↦ P >>= G D) := by
  unfold Uses at hg
  choose t ht using hg
  refine ⟨.sample P t, fun D ↦ ?_⟩
  simp only [Tree.run, ht]

theorem extra (t : Tree V α n) (k : ℕ) : Uses (k+n) (fun D ↦ t.run D) := by
  induction t with
  | done P => exact free P
  | sample P next ih => exact sample P _ ih
  | ask v next ih =>
    unfold Uses at ih
    choose u hu using ih
    refine ⟨.ask v u, fun D ↦ ?_⟩
    simp only [Tree.run, hu]

theorem more {F : Obs V → ProbComp α} (k : ℕ) (hf : Uses n F) : Uses (n+k) F := by
  obtain ⟨t,ht⟩ := hf
  rw [Nat.add_comm]
  rw [← funext ht]
  exact extra t k

theorem after (t : Tree V α n) (G : Obs V → α → ProbComp β)
    (hg : ∀ x, Uses m (fun D ↦ G D x)) :
    Uses (m+n) (fun D ↦ t.run D >>= G D) := by
  induction t with
  | done P => exact more _ (sample P G hg)
  | sample P next ih =>
    simp only [Tree.run, bind_assoc]
    exact sample P _ ih
  | ask v next ih =>
    unfold Uses at ih
    choose u hu using ih
    refine ⟨.ask v u, fun D ↦ ?_⟩
    simp only [Tree.run, bind_assoc, hu]

theorem bind (F : Obs V → ProbComp α) (G : Obs V → α → ProbComp β)
    (hf : Uses n F) (hg : ∀ x, Uses m (fun D ↦ G D x)) :
    Uses (m+n) (fun D ↦ F D >>= G D) := by
  obtain ⟨t,ht⟩ := hf
  simp_rw [← ht]
  exact after t G hg

theorem choice {F G : Obs V → ProbComp Bool} (hf : Uses n F) (hg : Uses n G) :
    Uses n (fun D ↦ signedChoice (F D) (G D)) := by
  unfold signedChoice
  refine sample _ _ ?_
  intro b
  cases b
  · have h := bind (m := 0) G (fun _ b ↦ pure (!b)) hg (fun _ ↦ free _)
    rw [Nat.zero_add] at h
    simp only [Bool.false_eq_true, ↓reduceIte, map_eq_bind_pure_comp, Function.comp_def]
    exact h
  exact hf

variable (T : Obs V → α → ProbComp Bool)

theorem gated (ht : ∀ x, Uses n (fun D ↦ T D x)) (S : ProbComp α) (x : α) :
    Uses (n+n) (fun D ↦ gate (T D) (S >>= T D) x) := by
  unfold gate
  refine bind _ _ (sample S T ht) ?_
  intro b
  cases b
  · exact free _
  exact ht x

theorem squared (ht : ∀ x, Uses n (fun D ↦ T D x)) (S U : ProbComp α) (x : α) :
    Uses (n+n) (fun D ↦ square S U (T D) x) :=
  choice (gated T ht S x) (gated T ht U x)

theorem compared (ht : ∀ x, Uses n (fun D ↦ T D x)) (U : ProbComp α) (x y : α) :
    Uses (n+n) (fun D ↦ Twin.compare U (T D) x y) :=
  choice (squared T ht _ _ y) (sample U _ (squared T ht _ _))

section Batch
open Recycle Restriction GSWQuadraticPreimage
variable {q d r s : ℕ} [NeZero q]
local notation "Raw" j:arg => BatchTranscript (ZMod q) d j

theorem joint (χ : ProbComp (ZMod q)) (A : Obs V → Raw r → ProbComp Bool)
    (B : Obs V → Raw s → ProbComp Bool)
    (ha : ∀ x, Uses n (fun D ↦ A D x)) (hb : ∀ x, Uses n (fun D ↦ B D x))
    (X : Raw (r+s)) :
    Uses (n+n) (fun D ↦ Joint.test χ (A D) (B D) X) := by
  unfold Joint.test draw
  refine sample _ _ ?_
  intro i
  fin_cases i
  · exact squared A ha _ _ (splitEquiv (ZMod q) d r s X).1
  · exact squared B hb _ _ (splitEquiv (ZMod q) d r s X).2

theorem twin {γ : Type} [Fintype γ] [SampleableType γ]
    (a : ℕ) (K : Obs V → Raw (d.choose 2) → ProbComp Bool)
    (hk : ∀ x, Uses n (fun D ↦ K D x)) (G : γ → Vec q d)
    (X : Raw (d.choose 2 + d.choose 2)) :
    Uses (n+n) (fun D ↦ Twin.test a (K D) G X) := by
  unfold Twin.test Color.mix
  refine sample _ _ fun i ↦ ?_
  let Y := splitEquiv (ZMod q) d (d.choose 2) (d.choose 2) X
  exact compared (fun D ↦ Twin.translate a (K D) (G i)) (fun x ↦ hk _)
    ($ᵗ Raw (d.choose 2)) Y.1 Y.2

end Batch

section Family
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Path.Initial
variable (k : ℕ)

def compiled (D : ViewObserver k) :=
  Core.test (Slot.full k) (cutoff k) (native k) (publicSamples k) (wideRadius k) (retries k) D

def zeroTest (D : ViewObserver k) :=
  NoiseFlooding.reduction (fresh k) (liftObserver (native k) (dimension k) (publicSamples k) D)

theorem compiled_once (x) : Uses 1 (fun D ↦ compiled k D x) := by
  unfold compiled Core.test
  refine sample _ _ fun y ↦ ?_
  unfold Restriction.reduce
  refine sample _ _ fun b ↦ ?_
  refine sample _ _ fun B ↦ ?_
  exact once _

theorem zero_once (x) : Uses 1 (fun D ↦ zeroTest k D x) := by
  unfold zeroTest NoiseFlooding.reduction
  exact sample _ _ fun _ ↦ once _

def combined (c : ℕ) (D : ViewObserver k) :=
  Joint.test (narrow k) (zeroTest k D)
    (Twin.test (cutoff k) (compiled k D) (Path.Initial.draw (length c k)))

theorem four (c : ℕ) (x) : Uses 4 (fun D ↦ combined k c D x) := by
  exact joint (n := 2) (narrow k) (zeroTest k)
    (fun D ↦ Twin.test (cutoff k) (compiled k D) (Path.Initial.draw (length c k)))
    (fun y ↦ more 1 (zero_once k y))
    (twin (cutoff k) (compiled k) (compiled_once k) _) x

theorem challenge_bound (c : ℕ) (x) :
    ∃ t : Tree (GSWStoredSecurityView.StoredView (native k) (dimension k) (publicSamples k)) Bool 4,
      ∀ D : ∀ j, ViewObserver j, t.run (D k) = Path.Initial.challenge c D k x := by
  obtain ⟨t,ht⟩ := four k c x
  exact ⟨t,fun D ↦ ht (D k)⟩

def side (c step : ℕ) (D : ViewObserver k) :=
  Restriction.adjacent (rest c k)
    (fun j ↦ Path.stage (Slot.full k) (narrow k) (cutoff k) (compiled k D)
      (length c k + j)) step

theorem side_once (c step : ℕ) : Uses 1 (side k c step) := by
  unfold side Restriction.adjacent
  refine sample _ _ fun j ↦ ?_
  unfold Path.stage
  refine sample _ _ fun X ↦ ?_
  refine sample _ _ fun w ↦ ?_
  exact compiled_once k _

theorem remaining_bound (c : ℕ) :
    ∃ left right : Tree (GSWStoredSecurityView.StoredView (native k) (dimension k)
        (publicSamples k)) Bool 1,
      ∀ D : ∀ j, ViewObserver j,
        (left.run (D k)).boolDistAdvantage (right.run (D k)) =
          remainingGap c D k := by
  obtain ⟨left,hl⟩ := side_once k c 0
  obtain ⟨right,hr⟩ := side_once k c 1
  refine ⟨left,right,fun D ↦ ?_⟩
  rw [hl, hr]
  rfl

end Family
end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Calls

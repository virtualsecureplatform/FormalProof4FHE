module
public import FormalProof4FHE.HasteBoots.WhirPrefixCharge
public import FormalProof4FHE.HasteBoots.WhirPowRetries

@[expose] public section
/-! Select a case by the first passing nonce on the shared tape.
A schedule that has exhausted its inputs cannot return a new answer,
even if the retry counter keeps growing and the cases vary with it. -/
namespace FormalProof4FHE.HasteBoots.WhirNonceSelector
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirLogSelection (Case)
open WhirLifetimeSearch (output)
open WhirSharedMachine (shared)
open WhirAdaptiveInputs (powTest pow_hit)
open WhirMachinePrefixes (powPass)
open WhirPowRetries (cycle)
open WhirJointQueries (Seed)
open WhirForcedLifetime (uncertified)
open WhirCertificateInterval (lower failed)
open scoped Classical
noncomputable section

variable (b : ℕ) (schedule : ℕ → Input) (pick : ℕ → Case)

def step : ℕ ⊕ ℕ → OracleMachine.Command (ℕ ⊕ ℕ) Case
  | .inl i => .hash (schedule i) fun d =>
    if powPass (2^(24-b)) d then .inr i else .inl (i+1)
  | .inr i => .done (pick i)

def hit (i : ℕ) := (powTest (2^(24-b)) (schedule i)).hit

def first (i : ℕ) (w : World) :=
  w ∈ hit b schedule i ∧ ∀ j < i, w ∉ hit b schedule j

theorem result (q i : ℕ) (w : World) (c : Case) :
    output (step b schedule pick) (.inl i) q w = .inr c ↔
      ∃ k, i ≤ k ∧ k < i+q ∧ pick k = c ∧ w ∈ hit b schedule k ∧
        ∀ j, i ≤ j → j < k → w ∉ hit b schedule j := by
  induction q generalizing i with
  | zero =>
    rw [show output (step b schedule pick) (.inl i) 0 w = .inl (.inl i) from rfl]
    simp only [reduceCtorEq,Nat.add_zero,false_iff,not_exists]
    rintro k ⟨a,h,_⟩
    omega
  | succ q ih =>
    change output (step b schedule pick)
      (if powPass (2^(24-b)) (sha512 (shared w) (schedule i)) then
        .inr i else .inl (i+1)) q w = .inr c ↔ _
    rw [← pow_hit]
    change output (step b schedule pick) (if w ∈ hit b schedule i then .inr i else .inl (i+1)) _ _ = _ ↔ _
    split
    next yes =>
      have done : output (step b schedule pick) (.inr i) q w = .inr (pick i) := by
        cases q <;> rfl
      rw [done,Sum.inr.injEq]
      constructor
      · intro h
        exact ⟨i,le_rfl,by omega,h,yes,by intros; omega⟩
      · rintro ⟨k,le,_,eq,_,miss⟩
        have same : i = k := le_antisymm le (le_of_not_gt fun lt => miss i le_rfl lt yes)
        exact same.symm ▸ eq
    next no =>
      rw [ih]
      constructor
      · rintro ⟨k,le,lt,eq,h,miss⟩
        refine ⟨k,by omega,by omega,eq,h,fun j a u => ?_⟩
        rcases a.eq_or_lt with rfl|l
        · exact no
        exact miss j l u
      · rintro ⟨k,le,lt,eq,h,miss⟩
        have ne : i ≠ k := fun e => no (e.symm ▸ h)
        exact ⟨k,by omega,by omega,eq,h,fun j a => miss j (by omega)⟩

theorem selected (q : ℕ) (w : World) (c : Case) :
    output (step b schedule pick) (.inl 0) q w = .inr c ↔
      ∃ i < q, pick i = c ∧ first b schedule i w := by
  simp [result,first]

theorem pending (q : ℕ) :
    WhirCertificateInterval.pending (step b schedule pick) (.inl 0) q =
      WhirPowRetries.pending b schedule q := by
  ext w
  have wait : w ∈ WhirCertificateInterval.pending (step b schedule pick) (.inl 0) q ↔
      ¬ ∃ c, output (step b schedule pick) (.inl 0) q w = .inr c := by
    simp only [WhirCertificateInterval.pending,Set.mem_ofPred_eq]
    cases output (step b schedule pick) (.inl 0) q w <;> simp
  rw [wait,WhirPowRetries.pending_eq]
  constructor
  · intro none
    apply Set.mem_iInter₂.mpr
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    intro h
    have ex : ∃ j, w ∈ hit b schedule j := ⟨i,h⟩
    exact none ⟨_,(selected b schedule pick q w _).mpr
      ⟨Nat.find ex,(Nat.find_min' ex (show w ∈ hit b schedule i from h)).trans_lt
        (Finset.mem_range.mp hi),rfl,Nat.find_spec ex,fun j lt => Nat.find_min ex lt⟩⟩
  · rintro avoid ⟨c,h⟩
    obtain ⟨i,hi,_,pass,_⟩ := (selected b schedule pick q w c).mp h
    exact Set.mem_iInter₂.mp avoid _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩) pass

def exhausted (q : ℕ) := ∀ i, ∃ j < q, schedule j = schedule i

theorem early {q : ℕ} (all : exhausted schedule q) {i : ℕ} {w : World}
    (win : first b schedule i w) : i < q := by
  obtain ⟨j,hj,eq⟩ := all i
  by_contra! le
  apply win.2 j (hj.trans_le le)
  unfold hit
  rw [eq]
  exact win.1

theorem exact {q : ℕ} (all : exhausted schedule q) :
    law (uncertified (step b schedule pick) (.inl 0)) =
      lower (step b schedule pick) (.inl 0) q := by
  refine le_antisymm ?_ (WhirCertificateInterval.interval _ _ q).1
  rw [WhirCertificateEvent.exact_event,← WhirCertificateInterval.failed_mass]
  apply measure_mono
  rintro w ⟨n,c,out,bad⟩
  obtain ⟨i,_,eq,h⟩ := (selected b schedule pick n w c).mp out
  exact ⟨c,(selected b schedule pick q w c).mpr ⟨i,early b schedule all h,eq,h⟩,bad⟩

theorem wrap (s : Seed) : exhausted (cycle s) (2^64) := by
  intro i
  exact ⟨i % 2^64,Nat.mod_lt _ (by positivity),by simp [cycle]⟩

theorem cycle_exact (s : Seed) :
    law (uncertified (step b (cycle s) pick) (.inl 0)) =
      lower (step b (cycle s) pick) (.inl 0) (2^64) :=
  exact _ _ _ (wrap s)

end
end FormalProof4FHE.HasteBoots.WhirNonceSelector

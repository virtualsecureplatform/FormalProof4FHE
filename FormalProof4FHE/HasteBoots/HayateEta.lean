module
public import FormalProof4FHE.HasteBoots.HayateRounds
public import FormalProof4FHE.HasteBoots.WhirEtaCounting
public import FormalProof4FHE.HasteBoots.WhirBooleanRows

@[expose] public section
/-!
# Unbatching the switching tables

The plain verifier combines the rows and their claims with powers of
one scalar η. A line estimate for independent row coefficients does
not establish agreement along this polynomial path. Here the path
degree may be as large as 26·1024 + 12. The exception includes both
the common-position conclusion and the unbatching of the claims.
-/
namespace FormalProof4FHE.HasteBoots.HayateEta

open Protocol16VirtualAndQromSecurity NativeFields HayateRounds
open WhirEtaAgreement WhirEtaCounting WhirEtaGeometry
open WhirAuxLinear (combine trap)
open WhirAgreement (matchesAt)
open LiftWhirAndGkr Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

abbrev maxDegree := 26 * 1024 + 12
def beta (prof : Protocol16BlowupProfile) := prof.pq128Schedules.2.logBlowup

variable (prof : Protocol16BlowupProfile)

def first : Checked (2^(11+beta prof)) (2^11) (round7AgreementUpper (beta prof)) :=
  lookup 11 (beta prof) table (by cases prof <;> decide +kernel)

/-- Both schedules use the same received word geometry and threshold. -/
theorem key_schedule (pq : Bool) :
    let s := schedule prof pq false
    s.roundVars 0 = 11 ∧ s.roundDomainBits 0 = 11 + beta prof ∧
    WhirClassicalRounds.factor s 0 = 0 ∧
    ∃ i : Fin s.numRounds, i.val = 0 ∧
      (checked prof pq false i ⟨0, Nat.succ_pos _⟩).cert.A = (first prof).cert.A := by
  cases prof <;> cases pq <;> decide +kernel

def path (δ : ℕ) :=
  let c := (first prof).cert
  budget (2^(11+beta prof)) (2^11-1) c.J c.B (δ*c.Z+(δ-1)) δ 5

theorem limit :
    let c := (first prof).cert
    2^(11+beta prof) - (2^11-1) ≤ 5 * (c.A - (2^11-1)) ∧
    c.J < goldilocksModulus ∧ path prof maxDegree ≤ keyEtaLimit := by
  cases prof <;> decide +kernel

theorem path_le {δ : ℕ} (bound : δ ≤ maxDegree) : path prof δ ≤ keyEtaLimit := by
  refine le_trans ?_ (limit prof).2.2
  unfold path budget ordinaryCost loss cost
  dsimp only
  gcongr

variable {F : Type} [Field F] [Fintype F] {δ : ℕ}

def extra (fn : F[X] →ₗ[F] F) (claim : Fin (δ+1) → F) (u : Witness F δ) :=
  univ.filter (trap (fun j => fn (u j) - claim j))

theorem recover (fn : F[X] →ₗ[F] F) (claim : Fin (δ+1) → F)
    (u : Witness F δ) (z : F) (safe : z ∉ extra fn claim u)
    (agree : fn (join u z) = combine claim z) : ∀ i, fn (u i) = claim i := by
  let gaps := fun j => fn (u j) - claim j
  have zero : combine gaps z = 0 := by
    simp only [combine,gaps,mul_sub,sum_sub_distrib,sub_eq_zero]
    simpa only [join, ← smul_eq_C_mul, map_sum, map_smul, smul_eq_mul, combine] using agree
  have ok : ¬ trap gaps z := fun h => safe (mem_filter.mpr ⟨mem_univ _,h⟩)
  exact fun i => sub_eq_zero.mp (WhirAuxLinear.recover gaps z ok zero i)

variable [CharP F goldilocksModulus]

/-- A common set of agreeing positions and all individual claims
    follow simultaneously. The scalar polynomial may depend on η. -/
theorem unbatch (pos : 0 < δ) (bound : δ ≤ maxDegree)
    (xs : Fin (2^(11+beta prof)) → F) (distinct : Function.Injective xs)
    (ys : Rows F (2^(11+beta prof)) δ) (fn : F[X] →ₗ[F] F) (claim : Fin (δ+1) → F) :
    ∃ exc : Finset F, exc.card ≤ keyEtaLimit ∧ ∀ z ∉ exc, ∀ p : F[X],
      p.natDegree < 2^11 → (first prof).cert.A ≤ (matchesAt xs (batch ys z) p).card →
      fn p = combine claim z →
      ∃ u : Witness F δ, p = join u z ∧
        (∀ j, (u j).natDegree < 2^11 ∧ fn (u j) = claim j) ∧
        ∀ i, p.eval (xs i) = batch ys z i ↔ ∀ j, (u j).eval (xs i) = ys j i := by
  let c := (first prof).cert
  have lim := limit prof
  have enough : 5 ≤ loss (2^(11+beta prof)) δ := by
    have hn := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 11 (beta prof))
    have hs := Nat.mul_le_mul hn pos
    unfold loss
    omega
  have fact (l : ℕ) (hl : l ≤ 2^11-1) : (l.factorial : F) ≠ 0 :=
    WhirTaylor.factorial l (hl.trans_lt (by decide : 2^11-1 < goldilocksModulus))
  have char (l : ℕ) (hl : 0 < l) (le : l ≤ c.J) : (l : F) ≠ 0 := by
    intro zero
    exact Nat.not_dvd_of_pos_of_lt hl (le.trans_lt lim.2.1)
      ((CharP.cast_eq_zero_iff F goldilocksModulus l).mp zero)
  obtain ⟨s,sz,good⟩ := WhirEtaCounting.power pos (by decide : 0 < 5) enough c xs ys
    (extra fn claim) (fun _ => WhirAuxLinear.count _) distinct lim.1 fact char
  refine ⟨s, sz.trans (path_le prof bound), fun z hz p deg many agree => ?_⟩
  obtain ⟨u,du,eq,all,clean⟩ := good z hz p (by omega) many
  have he : p = join u z := eq
  rw [he] at agree
  have each := recover fn claim u z clean agree
  exact ⟨u,he,fun i => ⟨by have := du i; omega,each i⟩,all⟩

theorem key_switch {g : ℕ} (size : g ≤ 1024)
    (xs : Fin (2^(11+beta prof)) → F) (distinct : Function.Injective xs)
    (ys : Rows F (2^(11+beta prof)) (26*g+12)) (w : ℕ → F) (claim : Fin (26*g+13) → F) :
    ∃ exc : Finset F, (exc.card : ℚ) / Fintype.card F ≤ (keyEtaLimit : ℚ) / Fintype.card F ∧
      ∀ z ∉ exc, ∀ p : F[X], p.natDegree < 2^11 →
      (first prof).cert.A ≤ (matchesAt xs (batch ys z) p).card →
      WhirBooleanRows.weight 11 w p = combine claim z →
      ∃ u : Witness F (26*g+12), p = join u z ∧
        (∀ j, (u j).natDegree < 2^11 ∧ WhirBooleanRows.weight 11 w (u j) = claim j) ∧
        ∀ i, p.eval (xs i) = batch ys z i ↔ ∀ j, (u j).eval (xs i) = ys j i := by
  obtain ⟨s,sz,h⟩ := unbatch prof (δ := 26*g+12) (by omega)
    (by unfold maxDegree; omega) xs distinct ys (WhirBooleanRows.weight 11 w) claim
  exact ⟨s, div_le_div_of_nonneg_right (Nat.cast_le.mpr sz) (by positivity), h⟩

end
end FormalProof4FHE.HasteBoots.HayateEta

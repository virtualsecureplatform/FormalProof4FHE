module
public import FormalProof4FHE.HasteBoots.HayateRustPanel

@[expose] public section
/-!
# One algebraic charge per slot and separate retry charges
-/
namespace FormalProof4FHE.HasteBoots.HayateRustPrices

open InputIndexedOracle (Input)
open HayateSide (Visible Space Memory bound)
open HayateDatabase (Probe cache)
open HayateFollow (Decoder follow constant)
open HayateTwoOracles (Program)
open HayateLogTransfer (observed)
open HayateFinding (rate)
open HayateProbeFinding (Rule)
open Quantum Finset
open HayateRustSelector (Detector)
open HayateExceptions (Tests loss)
open HayateHalting (Fits)
open HayateVerifier (wide wide_count)
open HayateQueryCosts (stop)
open HayateQueryCosts (mult one)
open HayateRustPanel (Slot fee fee_pos Panel)
open HayateConsistency (overhead)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {D Y V X B J : Type} [DecidableEq D]
def retry (q : ℕ) := (2:ℝ)^18 * (mult q * stop + 1/2^178)

def algebra (q : ℕ) :=
  (2:ℝ)^18 * (mult q * (1/2^294) + 1/2^178) +
    6 * (mult q * (1/2^294 + 1/2^267) + 1/2^178)

def role (q : ℕ) := 2048 * retry q + algebra q

def combined (q : ℕ) := role q + role q + 1/2^310 + overhead

def error (q calls : ℕ) := combined (2*(q+calls))

theorem monotone : Monotone combined := by
  intro q q' le
  unfold combined role retry algebra mult stop
  gcongr

theorem limit {q calls : ℕ} (hq : q ≤ 2^64) (hc : calls ≤ 2^40) :
    error q calls ≤ 1/2^131 := by
  refine (monotone (Nat.mul_le_mul_left 2 (Nat.add_le_add hq hc))).trans ?_
  norm_num [combined,role,retry,algebra,mult,stop,overhead]

theorem retry_pos (q : ℕ) : 0 ≤ retry q := by unfold retry mult stop; positivity

theorem slots (q : ℕ) : ∑ s, (mult q * fee s + 1/2^178) = algebra q := by
  rw [Fintype.sum_sum_type]
  simp only [fee,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,algebra]
  norm_cast

variable [Fintype D] [Fintype Y] [Nonempty Y] [Fintype X] [DecidableEq X]
    [Fintype B] [DecidableEq B] (a : Program D Y X B) (enc : X ↪ Input)
    (r : Panel D Y (Visible X B)) {q : ℕ}

/-- A sampler failure before the header has been recovered. -/
def early (f : D → Y) (z : Space X B) := ∃ i, Rule.hit enc (r.tests.interrupt i) f z

theorem abort (hq : q ≤ 2 * (2^64+2^40)) :
    observed a q (early enc r) ≤ retry q := by
  refine (HayateExceptions.any a q (fun i => Rule.hit enc (r.tests.interrupt i))).trans ?_
  have he : 0 ≤ stop := by unfold stop; positivity
  calc
    _ ≤ ∑ _ : Fin r.bill.length, (mult q * stop + 1/2^178) :=
      sum_le_sum fun i _ => (Rule.find enc a _ hq he (r.tests.few i)).trans (one hq he)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,retry]
      have hn : (r.bill.length : ℝ) ≤ 2^18 := by exact_mod_cast r.fits.1
      exact mul_le_mul_of_nonneg_right hn (by unfold mult stop; positivity)

variable [Nonempty D] [Fintype J] (choose : Visible X B → J) (which : Detector D J)
    (menu : J → Panel D Y (Visible X B))

def late (f : D → Y) (z : Space X B) :=
  ∃ s : Slot, HayateRustSelector.hit choose which (fun j => (menu j).slot s) enc f z

def charged (f : D → Y) (z : Space X B) :=
  (∃ j, early enc (menu j) f z) ∨ late enc choose which menu f z

omit [Fintype J] in
theorem fold (hq : q ≤ 2 * (2^64+2^40)) :
    observed a q (late enc choose which menu) ≤ algebra q := by
  rw [← slots]
  refine (HayateExceptions.any a q (fun s => HayateRustSelector.hit choose which
    (fun j => (menu j).slot s) enc)).trans (sum_le_sum fun s _ => ?_)
  exact (HayateRustSelector.find which enc a choose _ hq (fee_pos s)
    (fun j => (menu j).cheap s)).trans (one hq (fee_pos s))

theorem cost (hq : q ≤ 2 * (2^64+2^40)) (size : Fintype.card J ≤ 2048) :
    observed a q (charged enc choose which menu) ≤ role q := by
  refine (HayateExceptions.union a q _ _).trans (add_le_add ?_ (fold a enc choose which menu hq))
  refine (HayateExceptions.any a q (fun j => early enc (menu j))).trans ?_
  calc
    _ ≤ ∑ _ : J, retry q := sum_le_sum fun j _ => abort a enc _ hq
    _ ≤ _ := by
      rw [sum_const,card_univ,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (retry_pos q)
end
end FormalProof4FHE.HasteBoots.HayateRustPrices

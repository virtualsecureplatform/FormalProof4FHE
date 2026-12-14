module
public import FormalProof4FHE.HasteBoots.WhirLine
public import FormalProof4FHE.HasteBoots.WhirJointQueries
public import FormalProof4FHE.HasteBoots.WhirSharedShake

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirClassicalRounds
open WhirParameters LiftWhirAndGkr WhirInterpolation WhirLine WhirJointQueries
open InputIndexedOracle NativeTranscript Polynomial

set_option maxRecDepth 20000 in
/-- Additional interpolation certificate for the last auxiliary round,
where the agreement is already above the Johnson threshold. -/
theorem aux_last : bjPropC2CertValid (2^14) (2^7) 1489 5 4 58 109 = true := by
  decide

/-! The numerical part of Lemma C.1 (line degree one). All divisions are
cleared over the naturals. We use the legal choices L₀ = k and
L = D + ceil((A-D)/2) instead of computing the minima in (111). -/

def degrees (D J Z d : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | i+1 =>
    let prev := degrees D J Z d i
    let τ := 2*D-3
    let b := 1+τ*(J-i-1)
    let c := min b (τ*(d-i-1)+D)
    let f := (J-i)*c+(d-i)*(b-c)
    (prev.1+f, prev.2+Z*(2*b*c-c*c)+2*(1+τ*Z)*f)

def ordinaryNumerator (n D A b Z : ℕ) :=
  if b = 0 then Z*(A-D) else
    let ψ := 1+(2*D-1)*(2*b-1)+2*(b-(2*D+1))
    ((2*b-1)*Z+(n-(D+1))*b)*(A-D)+(n-D)*(b+Z*ψ)

def exceptionalNumerator (n D A J Z d L : ℕ) :=
  let f := degrees D J Z d d
  ordinaryNumerator n D A (J-d) Z * (A-L+1)*(L-D) +
    (n-L+1)*(n-D)*f.2*(L-D) + (n-L)*(n-D)*f.1*(A-D)*(A-L+1)

def threshold (D A : ℕ) := D + (A-D+1)/2

def countsOK (n k A B J Z : ℕ) : Bool :=
  let D := k-1
  let L := threshold D A
  decide (k ≤ A ∧ A ≤ n ∧ 1 ≤ J ∧ B ≤ J ∧ k ≤ L ∧ L ≤ A) &&
    decide ((n-D)*(degrees D J Z B B).1 + (J-B)*(A-D) ≤ (n*2^16)*(A-D)) &&
    (List.range (B+1)).all (fun d => decide (exceptionalNumerator n D A J Z d L ≤
      (n^2*2^32)*(A-D)*(A-L+1)*(L-D)))

set_option maxRecDepth 40000
set_option maxHeartbeats 1600000

structure Certificate (n k : ℕ) (agr : ℚ) where
  A : ℕ
  m : ℕ
  B : ℕ
  J : ℕ
  Z : ℕ
  valid : bjPropC2CertValid n k A m B J Z = true
  counts : countsOK n k A B J Z = true
  degree : 1 < k
  positive : 0 < m*A
  fraction : (A : ℚ) / n ≤ agr

abbrev Round (s : WhirSchedule) (tail i : ℕ) :=
  Certificate (2 ^ s.roundDomainBits i)
    (2 ^ s.roundVars i + if i = 0 then tail else 0)
    (round7AgreementUpper (s.roundLogInvRate i))

def main13 (i : Fin round7Role0C128Schedule.numRounds) : Round round7Role0C128Schedule 0 i.val := by
  change Fin 4 at i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | _ | i
  · change Certificate (2^20) (2^18) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 20 / 40), 40, 16, 76, 4200, bj_cert_step6_role0_r0_plain, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^19) (2^17) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 19 / 40), 36, 16, 68, 7228, bj_cert_r7_role0_r1_m17_beta2, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^17) (2^13) (round7AgreementUpper 4)
    exact ⟨(223 * 2 ^ 17 / 1000), 34, 21, 121, 7600, bj_cert_r7_role0_r2_m13_beta4, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^15) (2^9) (round7AgreementUpper 6)
    exact ⟨(11 * 2 ^ 15 / 100), 14, 10, 98, 3085, bj_cert_r7_role0_r3_m9_beta6, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · omega

def main14 (i : Fin round7Role0C128Schedule.numRounds) : Round round7Role0C128Schedule 228 i.val := by
  change Fin 4 at i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | _ | i
  · change Certificate (2^20) (2^18 + 228) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 20 / 40), 38, 16, 72, 7618, bj_cert_r7_role0_r0_veil_e4, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^19) (2^17) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 19 / 40), 36, 16, 68, 7228, bj_cert_r7_role0_r1_m17_beta2, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^17) (2^13) (round7AgreementUpper 4)
    exact ⟨(223 * 2 ^ 17 / 1000), 34, 21, 121, 7600, bj_cert_r7_role0_r2_m13_beta4, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^15) (2^9) (round7AgreementUpper 6)
    exact ⟨(11 * 2 ^ 15 / 100), 14, 10, 98, 3085, bj_cert_r7_role0_r3_m9_beta6, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · omega

def key13 (i : Fin step6Role2V13C128Schedule.numRounds) : Round step6Role2V13C128Schedule 0 i.val := by
  change Fin 2 at i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | i
  · change Certificate (2^13) (2^11) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 13 / 40), 36, 15, 68, 6616, bj_cert_step6_role2_v13_r0, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^12) (2^9) (round7AgreementUpper 3)
    exact ⟨(33 * 2 ^ 12 / 100), 18, 9, 47, 1856, bj_cert_step6_role2_v13_r1, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · omega

def key14 (i : Fin step6Role2V14C128Schedule.numRounds) : Round step6Role2V14C128Schedule 0 i.val := by
  change Fin 3 at i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | i
  · change Certificate (2^14) (2^12) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 14 / 40), 36, 15, 68, 8763, bj_cert_step6_role2_v14_r0, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^13) (2^10) (round7AgreementUpper 3)
    exact ⟨(33 * 2 ^ 13 / 100), 18, 9, 47, 2080, bj_cert_step6_role2_v14_r1, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^12) (2^7) (round7AgreementUpper 5)
    exact ⟨(17 * 2 ^ 12 / 100), 8, 4, 43, 178, bj_cert_step6_role2_v14_r2, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · omega

def aux14 (i : Fin round7Aux4M15C128Schedule.numRounds) : Round round7Aux4M15C128Schedule 0 i.val := by
  change Fin 4 at i
  obtain ⟨i, hi⟩ := i
  rcases i with _ | _ | _ | _ | i
  · change Certificate (2^17) (2^15) (round7AgreementUpper 2)
    exact ⟨(19 * 2 ^ 17 / 40), 36, 16, 68, 7044, bj_cert_r7_aux4_m15_r0_beta2, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^16) (2^13) (round7AgreementUpper 3)
    exact ⟨(33 * 2 ^ 16 / 100), 18, 9, 47, 2672, bj_cert_r7_aux4_m15_r1_beta3, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^15) (2^10) (round7AgreementUpper 5)
    exact ⟨(17 * 2 ^ 15 / 100), 8, 4, 43, 196, bj_cert_r7_aux4_m15_r2_beta5, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · change Certificate (2^14) (2^7) (round7AgreementUpper 7)
    exact ⟨1489, 5, 4, 58, 109, aux_last, by decide, by decide, by decide, by norm_num [round7AgreementUpper]⟩
  · omega

variable {F : Type} [Field F] [DecidableEq F] {n k bits lanes : ℕ} {agr : ℚ}

def agrees (xs : Fin n → F) (ys : Fin n → F[X]) (z : F) (p : F[X]) :=
  Finset.univ.filter fun j => p.eval (xs j) = (ys j).eval z

/-- For every challenge, a polynomial outside the interpolant solutions
has a bounded one-trial full-coset agreement event. -/
theorem outside (cert : Certificate n k agr)
    (xs : Fin n → F) (ys : Fin n → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ 1)
    (pos : 0 < lanes) (layout : Fin (2^bits) × Fin lanes ≃ Fin n)
    (fits : bits ≤ 64) :
    ∃ q : VectorP F (k-1) cert.A cert.m cert.B cert.J,
      (∀ i, Weight i.1.val cert.Z (q i)) ∧
      ∀ z : F, (fun i => (q i).eval z) ≠ 0 ∧
      ∀ p : F[X], p.natDegree < k →
        specialize (fun i => (q i).eval z) 1 p ≠ 0 →
        ∀ (tr : Transcript) (nonce : Seed → Nonce) (t b : ℕ), b = 17 ∨ b = 18 →
        law {w | let s := (seedPhase tr w).run.1
                 WhirMachinePrefixes.powPass (2^(24-b)) (sha512 w (powInput s (nonce s))) ∧
                 ∀ j ∈ (positions s (nonce s) bits t w).mergeSort.dedup,
                   j ∈ (whole lanes layout (agrees xs ys z p)).image Fin.val} ≤
          ENNReal.ofReal ((agr^t / ((2^b : ℕ) : ℚ) : ℚ) : ℝ) := by
  obtain ⟨q,weight,h⟩ := line_interpolant cert.valid cert.degree cert.positive xs ys distinct line
  refine ⟨q,weight,fun z => ⟨(h z).1,?_⟩⟩
  intro p deg nonzero tr nonce t b grind
  have lt : (agrees xs ys z p).card < cert.A := by
    by_contra! close
    exact nonzero ((h z).2 p deg _ close (fun _ hj => (Finset.mem_filter.mp hj).2))
  exact far_trial pos layout _ agr
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr lt.le) (by positivity)).trans cert.fraction)
    tr nonce t fits b grind

omit [Field F] [DecidableEq F] in
theorem numeric (cert : Certificate n k agr) :
    let D := k-1
    let L := threshold D cert.A
    (k ≤ cert.A ∧ cert.A ≤ n ∧ 1 ≤ cert.J ∧ cert.B ≤ cert.J ∧ k ≤ L ∧ L ≤ cert.A) ∧
    (n-D)*(degrees D cert.J cert.Z cert.B cert.B).1 + (cert.J-cert.B)*(cert.A-D) ≤
      (n*2^16)*(cert.A-D) ∧
    ∀ d ≤ cert.B, exceptionalNumerator n D cert.A cert.J cert.Z d L ≤
      (n^2*2^32)*(cert.A-D)*(cert.A-L+1)*(L-D) := by
  have h := cert.counts
  simp only [countsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  exact ⟨h.1.1,h.1.2,fun d hd => h.2 d (by omega)⟩

/-- If the list bound of Lemma C.1 holds, it fits the exact ledger used
by LiftWHIR. The hypothesis is the algebraic counting theorem itself. -/
theorem list_cap {a β : ℕ} (cert : Certificate (2^(a+β)) k agr) (size : ℕ)
    (paper : size * (cert.A-(k-1)) ≤
      (2^(a+β)-(k-1))*(degrees (k-1) cert.J cert.Z cert.B cert.B).1 +
        (cert.J-cert.B)*(cert.A-(k-1))) :
    size ≤ bjListSize a β := by
  have h := numeric cert
  have pos : 0 < cert.A-(k-1) := by have := cert.degree; omega
  unfold bjListSize
  rw [pow_add]
  exact Nat.le_of_mul_le_mul_right (paper.trans h.2.1) pos

theorem exceptional_cap {a β : ℕ} (cert : Certificate (2^(a+β)) k agr)
    (d size : ℕ) (hd : d ≤ cert.B)
    (paper : let D := k-1
             let L := threshold D cert.A
             size * (cert.A-D)*(cert.A-L+1)*(L-D) ≤
               exceptionalNumerator (2^(a+β)) D cert.A cert.J cert.Z d L) :
    size ≤ 2^(2*(a+β)+32) := by
  have h := numeric cert
  let L := threshold (k-1) cert.A
  have hk := cert.degree
  have pos : 0 < cert.A-(k-1) := by omega
  have pos' : 0 < L-(k-1) := by unfold L; omega
  have le := paper.trans (h.2.2 d hd)
  rw [pow_add, Nat.mul_comm 2 (a+β), pow_mul]
  exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_right
    (Nat.le_of_mul_le_mul_right le pos') (Nat.succ_pos _)) pos


def factor (sched : WhirSchedule) (i : ℕ) := sched.foldingFactors.getD i 0
def indexBits (sched : WhirSchedule) (i : ℕ) := sched.roundDomainBits i - factor sched i
def draws (sched : WhirSchedule) (i : ℕ) := sched.queries.getD i 0

def Dimensions (sched : WhirSchedule) :=
  ∀ i : Fin sched.numRounds,
    factor sched i ≤ sched.roundDomainBits i ∧ indexBits sched i ≤ 64 ∧
    0 < draws sched i ∧ draws sched i * 8 < 2^64 ∧
    sched.roundDomainBits i = sched.roundVars i + sched.roundLogInvRate i

theorem dimensions : Dimensions round7Role0C128Schedule ∧
    Dimensions step6Role2V13C128Schedule ∧ Dimensions step6Role2V14C128Schedule ∧
    Dimensions round7Aux4M15C128Schedule := by
  unfold Dimensions
  decide +kernel

def layout (sched : WhirSchedule) (valid : Dimensions sched) (i : Fin sched.numRounds) :
    Fin (2^indexBits sched i) × Fin (2^factor sched i) ≃ Fin (2^sched.roundDomainBits i) :=
  finProdFinEquiv.trans (finCongr (by
    rw [← pow_add, indexBits, Nat.sub_add_cancel (valid i).1]))

/-- The block starts at blockIndex * blockSize. -/
theorem address (sched : WhirSchedule) (valid : Dimensions sched) (i : Fin sched.numRounds)
    (j : Fin (2^indexBits sched i)) (k : Fin (2^factor sched i)) :
    (layout sched valid i (j,k)).val = j.val * 2^factor sched i + k.val := by
  change k.val + 2^factor sched i * j.val = _
  rw [Nat.mul_comm, Nat.add_comm]

open WhirMachinePrefixes WhirSharedShake
/-- Round-specific query bound for the shared SHAKE suite. The transcript
and received line are fixed for the search. No assertion is made here that
a folded opening is equivalent to a full-coset equality. -/
theorem outside_search {S : Type} (step : S → OracleMachine.Command S Bool) (start : S)
    (sched : WhirSchedule) (valid : Dimensions sched) (i : Fin sched.numRounds)
    (tail : ℕ) (cert : Round sched tail i.val)
    (xs : Fin (2^sched.roundDomainBits i) → F)
    (ys : Fin (2^sched.roundDomainBits i) → F[X])
    (distinct : Function.Injective xs) (line : ∀ j, (ys j).natDegree ≤ 1) :
    let k := 2^sched.roundVars i + if i.val = 0 then tail else 0
    let agr := round7AgreementUpper (sched.roundLogInvRate i)
    ∃ c : VectorP F (k-1) cert.A cert.m cert.B cert.J,
      (∀ j, Weight j.1.val cert.Z (c j)) ∧
      ∀ z : F, (fun j => (c j).eval z) ≠ 0 ∧
      ∀ p : F[X], p.natDegree < k →
        specialize (fun j => (c j).eval z) 1 p ≠ 0 →
        ∀ (s : Seed), s.1.length = 32 →
        ∀ (q : ℕ) (out : Log (S ⊕ Bool) → Nonce),
        law {w | let a := out (past step start q w).run
                 powPass (2^(24-18)) (InputIndexedOracle.block w (powInput s a) 0 64) ∧
                 ∀ j ∈ (positions s a (indexBits sched i) (draws sched i) w).mergeSort.dedup,
                   j ∈ (whole _ (layout sched valid i) (agrees xs ys z p)).image Fin.val} ≤
          ((q+1 : ℕ) : ENNReal) *
            ENNReal.ofReal ((agr^(draws sched i) / ((2^18 : ℕ) : ℚ) : ℚ) : ℝ) := by
  obtain ⟨c,weight,h⟩ := line_interpolant cert.valid cert.degree cert.positive xs ys distinct line
  refine ⟨c,weight,fun z => ⟨(h z).1,?_⟩⟩
  intro p deg nonzero s len q out
  have lt : (agrees xs ys z p).card < cert.A := by
    by_contra! close
    exact nonzero ((h z).2 p deg _ close (fun _ hj => (Finset.mem_filter.mp hj).2))
  exact shared_far_search step s _ start len (by positivity) (layout sched valid i) _ _
    ((div_le_div_of_nonneg_right (Nat.cast_le.mpr lt.le) (by positivity)).trans cert.fraction)
    q 18 (valid i).2.1 (Or.inr rfl) out

end FormalProof4FHE.HasteBoots.WhirClassicalRounds

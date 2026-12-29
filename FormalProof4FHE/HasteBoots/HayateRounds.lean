module
public import FormalProof4FHE.HasteBoots.HayateGoldSix
public import FormalProof4FHE.HasteBoots.WhirOrdinary

@[expose] public section
/-!
# Interpolation certificates for the unmasked unit-column schedules

The same list proof applies to the quartic and sextic fields. It retains
the certificate numerator until the final comparison. In particular the
largest domain, of size 2^21, fits into the existing 2^36 candidate slots.
The proof covers the zero-fold first round and its repeated geometry.
-/
namespace FormalProof4FHE.HasteBoots.HayateRounds

open WhirParameters WhirSoundness LiftWhirAndGkr WhirClassicalRounds WhirCounting
open Protocol16VirtualAndQromSecurity NativeFields Polynomial
open scoped Classical
noncomputable section

set_option maxRecDepth 40000
set_option maxHeartbeats 2400000

variable {n k : ℕ} {agr : ℚ}

def listFits (c : Certificate n k agr) :=
  (n-(k-1)) * (degrees (k-1) c.J c.Z c.B c.B).1 + (c.J-c.B) * (c.A-(k-1)) ≤
    2^35 * (c.A-(k-1))

structure Checked (n k : ℕ) (agr : ℚ) where
  cert : Certificate n k agr
  limit : cert.B ≤ 21
  small : WhirTaylor.small cert
  slots : listFits cert
  fits : WhirIncidence.fits cert
  large : WhirFiber.large cert
  ordinary : WhirOrdinary.fits cert = true

local instance (c : Certificate n k agr) : Decidable (listFits c) := by
  unfold listFits
  infer_instance

/-- Each row is indexed by the logarithm of the message length and
    the logarithm of the inverse rate. -/
structure Entry where
  vars : ℕ
  beta : ℕ
  data : Checked (2^(vars+beta)) (2^vars) (round7AgreementUpper beta)

def validate (c : Certificate n k agr)
    (limit : c.B ≤ 21 := by decide)
    (small : WhirTaylor.small c := by unfold WhirTaylor.small; decide)
    (slots : listFits c := by decide)
    (fits : WhirIncidence.fits c := by unfold WhirIncidence.fits; decide)
    (large : WhirFiber.large c := by unfold WhirFiber.large WhirFiber.room; decide)
    (ordinary : WhirOrdinary.fits c = true := by decide) :
    Checked n k agr := ⟨c, limit, small, slots, fits, large, ordinary⟩

def witness (a b A m B J Z : ℕ)
    (valid : bjPropC2CertValid (2^(a+b)) (2^a) A m B J Z = true := by decide)
    (counts : countsOK (2^(a+b)) (2^a) A B J Z = true := by decide)
    (degree : 1 < 2^a := by decide) (positive : 0 < m*A := by decide)
    (fraction : (A : ℚ) / ↑(2^(a+b) : ℕ) ≤ round7AgreementUpper b := by
      norm_num [round7AgreementUpper, bjAgreementUpper, oneMinusDeltaUpper]) :
    Certificate (2^(a+b)) (2^a) (round7AgreementUpper b) :=
  ⟨A, m, B, J, Z, valid, counts, degree, positive, fraction⟩

def entry (a b : ℕ)
    (c : Checked (2^(a+b)) (2^a) (round7AgreementUpper b)) : Entry :=
  ⟨a,b,c⟩

-- Each witness records the two indices followed by A, m, B, J and Z.
def row6_3 := entry 6 3 (validate (witness 6 3 168 16 8 40 6960))
def row6_4 := entry 6 4 (validate (witness 6 4 228 23 14 82 46567))
def row6_5 := entry 6 5 (validate (witness 6 5 348 6 3 28 1329))
def row6_6 := entry 6 6 (validate (witness 6 6 450 12 9 79 12163))
def row6_7 := entry 6 7 (validate (witness 6 7 744 3 2 33 2938))
def row7_3 := entry 7 3 (validate (witness 7 3 337 17 8 43 8934))
def row7_4 := entry 7 4 (validate (witness 7 4 456 28 17 98 33834))
def row7_5 := entry 7 5 (validate (witness 7 5 696 6 3 29 1196))
def row7_6 := entry 7 6 (validate (witness 7 6 901 12 9 84 40350))
def row7_7 := entry 7 7 (validate (witness 7 7 1489 3 3 32 7544))
def row8_1 := entry 8 1 (validate (witness 8 1 368 5 1 7 575))
def row8_2 := entry 8 2 (validate (witness 8 2 486 31 13 58 20740))
def row8_3 := entry 8 3 (validate (witness 8 3 675 17 8 44 30988))
def row8_4 := entry 8 4 (validate (witness 8 4 913 29 19 103 36666))
def row8_5 := entry 8 5 (validate (witness 8 5 1392 6 3 29 2506))
def row8_6 := entry 8 6 (validate (witness 8 6 1802 12 11 82 22943))
def row8_7 := entry 8 7 (validate (witness 8 7 2978 3 3 33 10281))
def row9_1 := entry 9 1 (validate (witness 9 1 737 5 1 7 410))
def row9_2 := entry 9 2 (validate (witness 9 2 972 34 15 64 11912))
def row9_3 := entry 9 3 (validate (witness 9 3 1351 17 9 44 7224))
def row9_5 := entry 9 5 (validate (witness 9 5 2785 6 3 29 3880))
def row9_6 := entry 9 6 (validate (witness 9 6 3604 13 10 87 34441))
def row9_7 := entry 9 7 (validate (witness 9 7 5957 3 3 34 10720))
def row10_1 := entry 10 1 (validate (witness 10 1 1474 5 1 7 1626))
def row10_2 := entry 10 2 (validate (witness 10 2 1945 34 15 64 19603))
def row10_3 := entry 10 3 (validate (witness 10 3 2703 17 9 44 13446))
def row10_4 := entry 10 4 (validate (witness 10 4 3653 32 19 114 35678))
def row10_5 := entry 10 5 (validate (witness 10 5 5570 6 3 29 6816))
def row10_6 := entry 10 6 (validate (witness 10 6 7208 13 10 88 42516))
def row10_7 := entry 10 7 (validate (witness 10 7 11915 4 2 34 1720))
def row11_1 := entry 11 1 (validate (witness 11 1 2949 5 1 7 1264))
def row11_2 := entry 11 2 (validate (witness 11 2 3891 35 15 65 12691))
def row11_3 := entry 11 3 (validate (witness 11 3 5406 18 9 45 6019))
def row11_4 := entry 11 4 (validate (witness 11 4 7307 32 20 111 30648))
def row11_5 := entry 11 5 (validate (witness 11 5 11141 6 3 29 9002))
def row12_3 := entry 12 3 (validate (witness 12 3 10813 18 9 45 6532))
def row12_4 := entry 12 4 (validate (witness 12 4 14614 32 20 112 27855))
def row12_5 := entry 12 5 (validate (witness 12 5 22282 6 3 29 12015))
def row13_3 := entry 13 3 (validate (witness 13 3 21626 18 9 45 7364))
def row13_4 := entry 13 4 (validate (witness 13 4 29229 32 20 112 30829))
def row13_5 := entry 13 5 (validate (witness 13 5 44564 6 3 29 14433))
def row14_1 := entry 14 1 (validate (witness 14 1 23592 6 1 8 70))
def row14_2 := entry 14 2 (validate (witness 14 2 31129 35 15 66 19567))
def row14_3 := entry 14 3 (validate (witness 14 3 43253 18 9 45 7545))
def row14_4 := entry 14 4 (validate (witness 14 4 58458 32 20 112 34175))
def row14_5 := entry 14 5 (validate (witness 14 5 89128 6 3 29 16048))
def row15_1 := entry 15 1 (validate (witness 15 1 47185 6 1 8 70))
def row15_2 := entry 15 2 (validate (witness 15 2 62259 35 15 66 19945))
def row15_3 := entry 15 3 (validate (witness 15 3 86507 18 9 45 7639))
def row16_1 := entry 16 1 (validate (witness 16 1 94371 6 1 8 70))
def row16_2 := entry 16 2 (validate (witness 16 2 124518 35 15 66 20961))
def row16_3 := entry 16 3 (validate (witness 16 3 173015 18 9 45 7688))
def row17_1 := entry 17 1 (validate (witness 17 1 188743 6 1 8 70))
def row17_2 := entry 17 2 (validate (witness 17 2 249036 35 15 66 21509))
def row17_3 := entry 17 3 (validate (witness 17 3 346030 18 9 45 7752))
def row18_1 := entry 18 1 (validate (witness 18 1 377487 6 1 8 70))
def row18_2 := entry 18 2 (validate (witness 18 2 498073 35 15 66 21566))
def row18_3 := entry 18 3 (validate (witness 18 3 692060 18 9 45 7785))

def table : List Entry := [
    row6_3, row6_4, row6_5, row6_6, row6_7, row7_3, row7_4, row7_5,
    row7_6, row7_7, row8_1, row8_2, row8_3, row8_4, row8_5, row8_6,
    row8_7, row9_1, row9_2, row9_3, row9_5, row9_6, row9_7, row10_1,
    row10_2, row10_3, row10_4, row10_5, row10_6, row10_7, row11_1, row11_2,
    row11_3, row11_4, row11_5, row12_3, row12_4, row12_5, row13_3, row13_4,
    row13_5, row14_1, row14_2, row14_3, row14_4, row14_5, row15_1, row15_2,
    row15_3, row16_1, row16_2, row16_3, row17_1, row17_2, row17_3, row18_1,
    row18_2, row18_3
  ]

def schedules (prof : Protocol16BlowupProfile) (pq : Bool) :=
  if pq then prof.pq128Schedules else prof.classicalSchedules

def schedule (prof : Protocol16BlowupProfile) (pq lift : Bool) : WhirSchedule :=
  if lift then (schedules prof pq).1 else (schedules prof pq).2

def keyAt (sched : WhirSchedule) (i j : ℕ) :=
  (sched.roundVars i - j, sched.roundLogInvRate i)

def covers (sched : WhirSchedule) : Prop :=
  ∀ i : Fin sched.numRounds, factor sched i ≤ sched.roundVars i ∧
    ∀ j : Fin (factor sched i + 1),
      keyAt sched i j ∈ table.map (fun z => (z.vars,z.beta))

/-- A zero-width fold still has a received word and a certificate. -/
theorem coverage (prof : Protocol16BlowupProfile) (pq lift : Bool) :
    covers (schedule prof pq lift) ∧ Dimensions (schedule prof pq lift) := by
  unfold covers Dimensions
  cases prof <;> cases pq <;> cases lift <;> decide +kernel

/-- Retrieve the actual witness in the table. This matters when charging
    a bound that depends on its interpolation parameters. -/
def lookup (a b : ℕ) : (xs : List Entry) →
    (a,b) ∈ xs.map (fun z => (z.vars,z.beta)) →
    Checked (2^(a+b)) (2^a) (round7AgreementUpper b)
  | [], h => False.elim (by simp at h)
  | z :: zs, h =>
    if e : (a,b) = (z.vars,z.beta) then
      by rw [Prod.mk.inj e |>.1, Prod.mk.inj e |>.2]; exact z.data
    else lookup a b zs (by simpa [e] using h)

def checked (prof : Protocol16BlowupProfile) (pq lift : Bool)
    (i : Fin (schedule prof pq lift).numRounds)
    (j : Fin (factor (schedule prof pq lift) i + 1)) :
    let sched := schedule prof pq lift
    Checked (2^(sched.roundDomainBits i - j.val)) (2^(sched.roundVars i - j.val))
      (round7AgreementUpper (sched.roundLogInvRate i)) := by
  let sched := schedule prof pq lift
  have h := coverage prof pq lift
  have he : sched.roundDomainBits i - j.val =
      sched.roundVars i - j.val + sched.roundLogInvRate i := by
    have hf : factor sched i ≤ sched.roundVars i := (h.1 i).1
    have hj : j.val ≤ factor sched i := Nat.le_of_lt_succ j.isLt
    have hd : sched.roundDomainBits i = sched.roundVars i + sched.roundLogInvRate i :=
      (h.2 i).2.2.2.2
    omega
  change Checked (2^(sched.roundDomainBits i - j.val)) (2^(sched.roundVars i - j.val))
    (round7AgreementUpper (sched.roundLogInvRate i))
  rw [he]
  exact lookup _ _ table ((h.1 i).2 j)

namespace Checked
variable (c : Checked n k agr)
variable {F : Type} [Field F] [CharP F goldilocksModulus]

/-- An exact list bound for both native fields, independent of the
    extension degree. Arbitrary received words and distinct points are
    allowed. -/
theorem list_bound (xs ys : Fin n → F) (distinct : Function.Injective xs)
    (s : Finset F[X]) (close : ∀ p ∈ s, Close k c.cert.A xs ys p) :
    s.card ≤ 2^35 := by
  have ha := (numeric c.cert).1.1
  have hk := c.cert.degree
  have pos : 0 < c.cert.A - (k-1) := by omega
  apply Nat.le_of_mul_le_mul_right _ pos
  refine (close_list_numerator c.cert xs ys distinct ?_
    (regular_of_geometry c.cert xs ys distinct (WhirTaylor.gold_geometry c.cert c.small))
    s close).trans c.slots
  intro i hi hb hz
  have hB := c.limit
  have lt : i < goldilocksModulus := by unfold goldilocksModulus; omega
  exact Nat.not_dvd_of_pos_of_lt hi lt ((CharP.cast_eq_zero_iff F goldilocksModulus i).mp hz)


def candidate (xs ys : Fin n → F) (p : F[X]) : Prop :=
  p.natDegree < k ∧ agr ≤ ((WhirAgreement.matchesAt xs ys p).card : ℚ) / n

omit [CharP F goldilocksModulus] in
theorem contained (xs ys : Fin n → F) (p : F[X])
    (h : candidate (k := k) (agr := agr) xs ys p) : Close k c.cert.A xs ys p := by
  refine ⟨h.1, WhirAgreement.matchesAt xs ys p, ?_, fun _ hj => (Finset.mem_filter.mp hj).2⟩
  have hn : 0 < n := by
    have ha := (numeric c.cert).1
    have hk := c.cert.degree
    omega
  have le := (div_le_div_iff_of_pos_right (show (0:ℚ) < n by positivity)).mp
    (c.cert.fraction.trans h.2)
  exact_mod_cast le

include c in
/-- A total list without assuming completeness or a pre-existing decoder.
    Unused slots may contain zero. -/
theorem listed (xs ys : Fin n → F) (distinct : Function.Injective xs) :
    ∃ slot : Fin (2^35) → F[X], ∀ p, candidate (k := k) (agr := agr) xs ys p →
      ∃ j, slot j = p := by
  classical
  let good := {p | candidate (k := k) (agr := agr) xs ys p}
  have bound (t : Finset F[X]) (sub : ↑t ⊆ good) : t.card ≤ 2^35 :=
    c.list_bound xs ys distinct t (fun p hp => c.contained xs ys p (sub hp))
  have finite : good.Finite := by
    by_contra h
    obtain ⟨t,sub,sz⟩ := Set.Infinite.exists_subset_card_eq h (2^35+1)
    have := bound t sub
    omega
  let t := finite.toFinset
  have lt : t.card ≤ 2^35 := bound t (by simp [t])
  let slot := fun j : Fin (2^35) =>
    if h : j.val < t.card then (t.equivFin.symm ⟨j.val,h⟩).val else 0
  refine ⟨slot, fun p hp => ?_⟩
  let v : ↥t := ⟨p, by simpa [t,good] using hp⟩
  let i := t.equivFin v
  refine ⟨⟨i.val, i.isLt.trans_le lt⟩, ?_⟩
  simp only [slot, i.isLt, ↓reduceDIte]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply v)

theorem line [Fintype F] (card : WhirParameters.goldExt4Size ≤ Fintype.card F)
    (xs : Fin n → F) (distinct : Function.Injective xs) :
    WhirAgreement.Line (WhirAgreement.code xs (k-1) c.cert.A) (n^2*2^32-1) :=
  WhirOrdinary.gold_line_of_card card c.cert xs distinct c.small c.fits c.large c.ordinary

end Checked

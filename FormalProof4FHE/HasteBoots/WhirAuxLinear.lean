module
public import FormalProof4FHE.HasteBoots.WhirPriorScalars

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAuxLinear
open Polynomial Finset
open WhirGoldFour (K)
open WhirOtp (Memory Terms pad)
open scoped Classical
noncomputable section

section
variable {F : Type} [Field F] {n : ℕ}

def poly (a : Fin n → F) := ∑ i, monomial i.val (a i)

theorem coeff (a : Fin n → F) (j : Fin n) : (poly a).coeff j.val = a j := by
  rw [poly,finsetSum_coeff,sum_eq_single j]
  · simp
  · intro i _ ne
    simp [coeff_monomial,show i.val ≠ j.val from fun h => ne (Fin.ext h)]
  · simp

theorem degree (a : Fin (n+1) → F) : (poly a).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le (a i)).trans (Nat.le_of_lt_succ i.isLt)

def combine (a : Fin n → F) (z : F) := ∑ i, z^i.val * a i

theorem evaluate (a : Fin n → F) (z : F) : (poly a).eval z = combine a z := by
  simp only [poly,combine,eval_finsetSum,eval_monomial,mul_comm]

theorem head (a : F) (b : Fin n → F) (z : F) :
    combine (Fin.cons a b) z = a + ∑ i, z^(i.val+1) * b i := by
  rw [combine,Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,one_mul,Fin.cons_succ,Fin.val_succ]

def trap (a : Fin n → F) (z : F) := combine a z = 0 ∧ ∃ i, a i ≠ 0

theorem count [Fintype F] (a : Fin (n+1) → F) :
    (univ.filter (trap a)).card ≤ n := by
  refine (card_le_degree_of_subset_roots (p := poly a) ?_).trans (degree a)
  intro z hz
  obtain ⟨eq,i,ne⟩ := (mem_filter.mp hz).2
  have nz : poly a ≠ 0 := by
    intro h
    apply ne
    rw [← coeff a i,h,coeff_zero]
  exact (mem_roots nz).mpr ((evaluate a z).trans eq)

theorem recover (a : Fin n → F) (z : F) (good : ¬ trap a z) (eq : combine a z = 0) :
    ∀ i, a i = 0 := fun i => by
  by_contra ne
  exact good ⟨eq,i,ne⟩

/-- For simultaneous equalities, one incorrect row already bounds
the entire event. No factor for the number of rows is required. -/
theorem witness_count [Fintype F] (bad : F → Prop) [DecidablePred bad]
    (witness : ∀ z, bad z → ∃ a : Fin (n+1) → F, ∀ x, bad x → trap a x) :
    (univ.filter bad).card ≤ n := by
  by_cases h : ∃ z, bad z
  · obtain ⟨z,hz⟩ := h
    obtain ⟨a,ha⟩ := witness z hz
    refine (card_le_card ?_).trans (count a)
    exact fun x hx => mem_filter.mpr ⟨mem_univ _,ha x (mem_filter.mp hx).2⟩
  · push Not at h
    simp [h]

end

structure Equation where
  constant : K
  aux : Terms
  gate : Terms

def Equation.value (e : Equation) (aux gate : Memory) :=
  e.constant + WhirOtp.eval aux e.aux + WhirOtp.eval gate e.gate

def otp (ts : Terms) (rhs : K) : Equation := ⟨-rhs,ts,[]⟩

theorem otp_value (ts : Terms) (rhs : K) (aux gate : Memory) :
    (otp ts rhs).value aux gate = WhirOtp.residual aux ts rhs := by
  simp [otp,Equation.value,WhirOtp.residual,WhirOtp.eval]

structure Ledger (n : ℕ) where
  aux : Memory
  gate : Memory
  equations : Fin n → Equation
  j4Mask : ℕ
  j4Gate : ℕ
  blindAux : ℕ
  blindGate : ℕ

variable {n : ℕ}
namespace Ledger

def constant (l : Ledger n) (z : K) :=
  ∑ i, z^(i.val+1) * (l.equations i).constant

def auxTerms (l : Ledger n) (z : K) := WhirOtp.joined fun i =>
  WhirOtp.scaled (z^(i.val+1)) (l.equations i).aux

def gateTerms (l : Ledger n) (z : K) := WhirOtp.joined fun i =>
  WhirOtp.scaled (z^(i.val+1)) (l.equations i).gate

def auxValue (l : Ledger n) (z : K) :=
  pad l.aux l.blindAux - pad l.aux l.j4Mask + WhirOtp.eval l.aux (l.auxTerms z)

def gateValue (l : Ledger n) (z : K) :=
  pad l.gate l.blindGate + pad l.gate l.j4Gate + WhirOtp.eval l.gate (l.gateTerms z)

/-- Neither the anchor nor the two dedicated blind slots need be zero. -/
def coefficients (l : Ledger n) : Fin (n+1) → K :=
  Fin.cons (pad l.aux l.blindAux - pad l.aux l.j4Mask +
    (pad l.gate l.blindGate + pad l.gate l.j4Gate))
    (fun i => (l.equations i).value l.aux l.gate)

theorem ledger (l : Ledger n) (z y : K) :
    combine l.coefficients z =
      (l.auxValue z - (-(l.constant z + y))) + (l.gateValue z - y) := by
  rw [coefficients,head]
  simp only [auxValue,gateValue,constant,auxTerms,gateTerms,WhirOtp.eval_joined,
    WhirOtp.eval_scaled,Equation.value,mul_add,sum_add_distrib]
  ring

theorem exact_eqs (l : Ledger n) (z y : K) (ok : ¬ trap l.coefficients z)
    (a : l.auxValue z = -(l.constant z + y)) (g : l.gateValue z = y) :
    ∀ i, (l.equations i).value l.aux l.gate = 0 := by
  have zero : combine l.coefficients z = 0 := by rw [l.ledger z y,a,g]; ring
  intro i
  simpa only [coefficients,Fin.cons_succ] using recover _ _ ok zero i.succ

end Ledger

/-- The five extra terms on the auxiliary root and the one extra
term on the gate root in the root-fold challenge. -/
structure Terminal where
  y : K
  publicA : K
  publicB : K
  auxA : K
  auxB : K
  gateC : K
  maskC : K
  maskEval : K
  maskSum : K
  sent : Fin 4 → K
  initial : K
  current : K
  rho : K
  eqRZ : K

namespace Terminal

def sentMask (t : Terminal) :=
  (t.current - t.eqRZ * (t.sent 0 * t.sent 1 - (t.sent 2 - t.sent 3))) * t.rho⁻¹

def actual0 (t : Terminal) (l : Ledger n) (z : K) : Fin 6 → K :=
  ![l.auxValue z,t.auxA,t.auxB,t.maskC,t.maskEval,t.maskSum]

def claim0 (t : Terminal) (l : Ledger n) (z : K) : Fin 6 → K :=
  ![-(l.constant z + t.y),t.sent 0 - t.publicA,t.sent 1 - t.publicB,t.sent 3,
    t.sentMask,t.initial * t.rho⁻¹]

def actual3 (t : Terminal) (l : Ledger n) (z : K) : Fin 2 → K :=
  ![l.gateValue z,t.gateC]

def claim3 (t : Terminal) : Fin 2 → K := ![t.y,t.sent 2]

def Consistent (t : Terminal) :=
  t.sent 0 = t.publicA + t.auxA ∧ t.sent 1 = t.publicB + t.auxB ∧
  t.sent 2 = t.gateC ∧ t.sent 3 = t.maskC ∧
  t.initial = t.rho * t.maskSum ∧
  t.current = t.eqRZ * ((t.publicA+t.auxA)*(t.publicB+t.auxB) - (t.gateC-t.maskC)) +
    t.rho * t.maskEval

theorem terminal (t : Terminal) (l : Ledger n) (z : K) (nz : t.rho ≠ 0)
    (a : ∀ i, (t.actual0 l z - t.claim0 l z) i = 0)
    (g : ∀ i, (t.actual3 l z - t.claim3) i = 0) :
    t.Consistent ∧ l.auxValue z = -(l.constant z + t.y) ∧ l.gateValue z = t.y := by
  have ha (i) := sub_eq_zero.mp (show t.actual0 l z i - t.claim0 l z i = 0 from a i)
  have hg (i) := sub_eq_zero.mp (show t.actual3 l z i - t.claim3 i = 0 from g i)
  have A : t.auxA = t.sent 0 - t.publicA := ha 1
  have B : t.auxB = t.sent 1 - t.publicB := ha 2
  have C : t.sent 2 = t.gateC := (hg 1).symm
  have D : t.sent 3 = t.maskC := (ha 3).symm
  have M : t.maskEval = t.sentMask := ha 4
  have S : t.maskSum = t.initial * t.rho⁻¹ := ha 5
  have a' : t.sent 0 = t.publicA + t.auxA := by rw [A]; ring
  have b' : t.sent 1 = t.publicB + t.auxB := by rw [B]; ring
  refine ⟨⟨a',b',C,D,?_,?_⟩,ha 0,hg 0⟩
  · rw [S,mul_comm t.rho, mul_assoc,inv_mul_cancel₀ nz,mul_one]
  · rw [M,sentMask,a',b',C,D,mul_comm t.rho, mul_assoc _ t.rho⁻¹,inv_mul_cancel₀ nz,mul_one]
    ring

end Terminal

theorem combine_sub {r : ℕ} (a b : Fin r → K) (z : K) :
    combine (a-b) z = combine a z - combine b z := by
  simp only [combine,Pi.sub_apply,mul_sub,sum_sub_distrib]

structure Cross where
  actual : Fin 4 → Fin 4 → K
  sent : Fin 4 → Fin 4 → K

def Cross.Bound (x : Cross) (l : Ledger n) (t : Terminal) (z g : K) :=
  x.actual 0 0 = combine (t.actual0 l z) g ∧ x.sent 0 0 = combine (t.claim0 l z) g ∧
  x.actual 3 3 = combine (t.actual3 l z) g ∧ x.sent 3 3 = combine t.claim3 g

def Cross.checked (x : Cross) (beta : K) :=
  ∀ i, combine (x.actual i) beta = combine (x.sent i) beta

def Cross.bad (x : Cross) (beta : K) := x.checked beta ∧ x.actual ≠ x.sent

theorem cross_count (x : Cross) : (univ.filter x.bad).card ≤ 3 := by
  apply witness_count
  rintro _ ⟨_,ne⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hi
  refine ⟨x.actual i - x.sent i,fun z h => ⟨?_,j,sub_ne_zero.mpr hj⟩⟩
  rw [combine_sub,h.1 i,sub_self]

def foldBad (l : Ledger n) (t : Terminal) (z g : K) :=
  combine (t.actual0 l z - t.claim0 l z) g = 0 ∧
  combine (t.actual3 l z - t.claim3) g = 0 ∧
  (t.actual0 l z ≠ t.claim0 l z ∨ t.actual3 l z ≠ t.claim3)

theorem fold_count (l : Ledger n) (t : Terminal) (z : K) :
    (univ.filter (foldBad l t z)).card ≤ 5 := by
  by_cases diff : t.actual0 l z ≠ t.claim0 l z
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp diff
    apply witness_count
    exact fun _ _ => ⟨t.actual0 l z - t.claim0 l z,fun _ h => ⟨h.1,i,sub_ne_zero.mpr hi⟩⟩
  · refine le_trans (witness_count (n := 1) (foldBad l t z) ?_) (by decide)
    rintro _ ⟨_,_,bad⟩
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (bad.resolve_left diff)
    exact ⟨t.actual3 l z - t.claim3,fun _ h => ⟨h.2.1,i,sub_ne_zero.mpr hi⟩⟩

theorem extract (l : Ledger n) (t : Terminal) (x : Cross) (z g beta : K)
    (nz : t.rho ≠ 0) (bound : x.Bound l t z g) (eq : x.checked beta)
    (lin : ¬ trap l.coefficients z) (fold : ¬ foldBad l t z g) (cross : ¬ x.bad beta) :
    t.Consistent ∧ (∀ i, (l.equations i).value l.aux l.gate = 0) ∧ x.actual = x.sent := by
  have all : x.actual = x.sent := by
    by_contra ne
    exact cross ⟨eq,ne⟩
  obtain ⟨a,b,c,d⟩ := bound
  have both : ¬ (t.actual0 l z ≠ t.claim0 l z ∨ t.actual3 l z ≠ t.claim3) :=
    fun h => fold ⟨by rw [combine_sub,← a,← b,all,sub_self],
      by rw [combine_sub,← c,← d,all,sub_self],h⟩
  push Not at both
  obtain ⟨terminal,aux,gate⟩ := t.terminal l z nz
    (by rw [both.1,sub_self]; exact fun _ => rfl)
    (by rw [both.2,sub_self]; exact fun _ => rfl)
  exact ⟨terminal,l.exact_eqs z t.y lin aux gate,all⟩

end
end FormalProof4FHE.HasteBoots.WhirAuxLinear

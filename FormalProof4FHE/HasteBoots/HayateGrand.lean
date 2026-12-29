module
public import FormalProof4FHE.HasteBoots.HayateProductTree

@[expose] public section
/-!
# Tuple challenges for a batch of lookup requests

Multiplicities have passed the integer preflight. The first rejected
reciprocal is treated as a loss. This permits an arbitrary continuation
on a retry, including the implementation's rejection loop.
-/
namespace FormalProof4FHE.HasteBoots.HayateGrand

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateCandidates.Book (unionRisk union_count)
open HayateScript HayateChecks HayateLookup
open HayateCubic (Pool)
open HayateProductLayer (Level Claims)
open HayateProductTree (grand)
open WhirAuxLinear (combine)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {I : Type} {log : Log} {k t n j : ℕ}

theorem no_overflow (m : Fin t → ℕ) (u32 : ∀ i, m i < 2^32) (cap : t ≤ 1024) :
    ∑ i, m i < 2^64 := by
  have h := sum_le_sum (s := univ) (fun i _ => (u32 i).le)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  exact (h.trans (Nat.mul_le_mul_right _ cap)).trans_lt (by decide)

structure Job (I : Type) (n : ℕ) where
  degree : ℕ
  columns : degree ≤ 2
  entries : ℕ
  bound : entries ≤ 1024
  table : Rows K entries degree
  mult : Fin entries → ℕ
  size : ∑ l, mult l = 2^n
  source : I → Fin (degree+1) → Row

abbrev Coins (j : ℕ) := Fin j → K × K

namespace Job

variable (p : Pool I) (job : Job I n) (fits : n ≤ 31)

def tuples (i : I) : Rows K (2^n) job.degree := fun l h => job.source i h l.val

def valid (i : I) := contains job.table (job.tuples i)
def lhs (c : K × K) (i : I) : Row := fun l => c.2 + combine (fun h => job.source i h l) c.1
def rhs (c : K × K) :=
  ∏ l, (c.2 + combine (job.table l) c.1)^(job.mult l)

def retry (c : K × K) := rejected job.table c.1 c.2

theorem first (i : I) :
    (univ.filter (lost job.table (job.tuples i))).card ≤ 2^53 :=
  (hash_count _ _).trans ((Nat.mul_le_mul job.bound job.columns).trans (by decide))

def exceptional (y z : K) := rejected job.table y z ∨
  unionRisk p.list (fun i => merged job.table (job.tuples i) job.mult y) z

include fits in
theorem second (y : K) : (univ.filter (exceptional p job y)).card ≤ 2^88 := by
  have h := union_count p.list (fun i => merged job.table (job.tuples i) job.mult y) (2^n)
    (fun i _ => product_count _ _ _ _ job.size)
  have g := (reject_count job.table y).trans (Nat.add_le_add_right job.bound 1)
  have l : 2^n ≤ 2^31 := Nat.pow_le_pow_right (by decide) fits
  exact (HayateSumcheck.either_le _ _ _ (fun _ h => h)).trans
    ((Nat.add_le_add g (h.trans (Nat.mul_le_mul p.bound l))).trans (by decide))

def play (cap : n ≤ 31) : Script (K × K) [false,false] :=
  (p.ask (fun i => lost job.table (job.tuples i)) (fun i _ => job.first i)).bind fun y =>
  (Script.small _ (second p job cap y)).map fun raw => (y,HayateQuantumFold.scalar raw)

theorem clean {cap : n ≤ 31} {c : K × K} (safe : Safe log)
    (run : Runs log (play p job cap) c) :
    ¬ job.retry c ∧ ∀ i ∈ p.list,
      (∏ l ∈ range (2^n), job.lhs c i l) = job.rhs c → job.valid i := by
  obtain ⟨y,hy,rs⟩ := run.bind
  obtain ⟨raw,hr,rfl⟩ := rs.map
  have hz := safe.scalar hr.small
  refine ⟨fun h => hz (Or.inl h),?_⟩
  intro i hi h
  apply HayateLookup.recover job.table (job.tuples i) job.mult y
    (z := HayateQuantumFold.scalar raw) (p.clean _ _ safe hy hi)
  · rintro (rej|err)
    · exact hz (Or.inl rej)
    exact hz (Or.inr ⟨i,hi,err⟩)
  rw [← Fin.prod_univ_eq_prod_range] at h
  exact h

end Job

variable (p : Pool I) (fits : n ≤ 31)

def draw : (j : ℕ) → (Fin j → Job I n) → Script (Coins j) (List.replicate (2*j) false)
  | 0, _ => .done Fin.elim0
  | j+1, u => (Job.play p (u 0) fits).bind fun c =>
      (draw j (Fin.tail u)).map fun cs => Fin.cons c cs

theorem runs (u : Fin j → Job I n) {c : Coins j} (run : Runs log (draw p fits j u) c) :
    ∀ l, Runs log (Job.play p (u l) fits) (c l) := by
  induction j with
  | zero => exact fun l => Fin.elim0 l
  | succ j ih =>
    rw [draw] at run
    obtain ⟨x,hx,rs⟩ := run.bind
    obtain ⟨xs,hxs,rfl⟩ := rs.map
    intro l
    cases l using Fin.cases with
    | zero => simpa using hx
    | succ l => simpa only [Fin.cons_succ] using! ih (Fin.tail u) hxs l

def retry (u : Fin j → Job I n) (c : Coins j) := ∃ l, (u l).retry (c l)
def leaves (u : Fin j → Job I n) (c : Coins j) (i : I) : Level j :=
  fun l => (u l).lhs (c l) i
def target (u : Fin j → Job I n) (c : Coins j) : Claims j := fun l => (u l).rhs (c l)

theorem recover (u : Fin j → Job I n) {c : Coins j} (safe : Safe log)
    (run : Runs log (draw p fits j u) c) :
    ¬ retry u c ∧ ∀ i ∈ p.list,
      grand n (leaves u c i) = target u c → ∀ l, (u l).valid i := by
  have h := fun l => Job.clean p (u l) safe (runs p fits u run l)
  exact ⟨fun ⟨l,err⟩ => (h l).1 err,fun i hi g l => (h l).2 i hi (congrFun g l)⟩

end
end FormalProof4FHE.HasteBoots.HayateGrand

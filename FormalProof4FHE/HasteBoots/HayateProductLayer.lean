module
public import FormalProof4FHE.HasteBoots.HayateCubic
public import FormalProof4FHE.HasteBoots.HayateCube

@[expose] public section
/-!
# One layer of the unmasked multiplicative GKR verifier

A single batch scalar combines the current claims. A cubic sumcheck
opens the children at a common suffix. One final scalar interpolates
their low bits for the next layer. A false pair in any request suffices
to count the last loss, since the verifier retains a claim per request.
-/
namespace FormalProof4FHE.HasteBoots.HayateProductLayer

open HayateGoldSix (K)
open HayateCandidates (Row)
open HayateCubic (Bank Pool Msgs Point)
open HayateOpening (weights weights_even weights_odd prefixScale)
open HayateScript HayateChecks
open WhirSharedSumcheck (fold folds dot)
open WhirAuxLinear (combine trap)
open Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

variable {j k : ℕ} {I : Type} {log : Log}

abbrev Level (j : ℕ) := Fin j → Row
abbrev Pairs (j : ℕ) := Fin j → K × K
abbrev Claims (j : ℕ) := Fin j → K

def parent (v : Level j) : Level j := fun i l => v i (2*l) * v i (2*l+1)
def read (v : Level j) (r : Point k) : Claims j := fun i => folds (List.ofFn r) (v i) 0
def children (v : Level j) (x : Point k) : Pairs j := fun i =>
  (folds (List.ofFn x) (fun l => v i (2*l)) 0,
   folds (List.ofFn x) (fun l => v i (2*l+1)) 0)
def products (u : Pairs j) : Claims j := fun i => (u i).1 * (u i).2
def mix (u : Pairs j) (z : K) : Claims j := fun i => (1-z)*(u i).1 + z*(u i).2
def loss (u v : Pairs j) (z : K) := u ≠ v ∧ mix u z = mix v z

theorem loss_count (u v : Pairs j) : (univ.filter (loss u v)).card ≤ 1 := by
  apply WhirAuxLinear.witness_count
  intro z hz
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hz.1
  let a := (u i).1 - (v i).1
  let b := (u i).2 - (v i).2
  refine ⟨![a,b-a],fun x hx => ⟨?_,?_⟩⟩
  · have h := congrFun hx.2 i
    simp only [mix] at h
    simp [combine,Fin.sum_univ_two,a,b]
    linear_combination h
  · by_contra! zero
    have ha : a = 0 := zero 0
    have hb : b-a = 0 := zero 1
    rw [ha,sub_zero] at hb
    exact hi (Prod.ext (sub_eq_zero.mp ha) (sub_eq_zero.mp hb))

theorem fold_mix (xs : List K) (a b : Row) (x : K) (l : ℕ) :
    folds xs (fun i => (1-x)*a i + x*b i) l =
      (1-x)*folds xs a l + x*folds xs b l := by
  induction xs generalizing a b with
  | nil => rfl
  | cons y ys ih =>
    have h : WhirSharedSumcheck.fold (fun i => (1-x)*a i + x*b i) y =
        fun i => (1-x)*WhirSharedSumcheck.fold a y i + x*WhirSharedSumcheck.fold b y i := by
      funext i
      unfold WhirSharedSumcheck.fold
      ring
    rw [folds,h,ih,folds,folds]

theorem read_children (v : Level j) (x : Point k) (z : K) :
    read v (k := k+1) (Fin.cons z x) = mix (children v x) z := by
  funext i
  have e : WhirSharedSumcheck.fold (v i) z =
      fun l => (1-z) * v i (2*l) + z * v i (2*l+1) := by
    funext l
    unfold WhirSharedSumcheck.fold
    ring
  simp only [read,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,folds,e]
  exact fold_mix _ (fun l => v i (2*l)) (fun l => v i (2*l+1)) z 0

theorem dot_read (xs : List K) (a : Row) :
    dot (2^xs.length) a (weights xs) = folds xs a 0 := by
  induction xs generalizing a with
  | nil => simp [dot,weights,folds]
  | cons z zs ih =>
    rw [folds,← ih,List.length_cons,pow_succ',dot,WhirSharedSumcheck.pair,dot]
    apply sum_congr rfl
    intro l _
    rw [weights_even,weights_odd,WhirSharedSumcheck.fold]
    ring

def bank (r : Point k) (a : K) (v : Level j) : Bank j :=
  ⟨fun i => a^i.val,weights (List.ofFn r),
    fun i l => v i (2*l),fun i l => v i (2*l+1)⟩

theorem first (r : Point k) (a : K) (v : Level j) :
    (bank r a v).total k = combine (read (parent v) r) a := by
  apply sum_congr rfl
  intro i _
  simp only [bank,read,← dot_read,List.length_ofFn,dot,parent]
  congr 1
  exact sum_congr rfl (fun l _ => mul_comm _ _)

def lastValue (r x : Point k) (a : K) (u : Pairs j) :=
  prefixScale (List.ofFn r) (List.ofFn x) * combine (products u) a

theorem last (r x : Point k) (a : K) (v : Level j) :
    ((bank r a v).restrict (List.ofFn x)).total 0 = lastValue r x a (children v x) := by
  have ew : folds (List.ofFn x) (weights (List.ofFn r)) 0 =
      prefixScale (List.ofFn r) (List.ofFn x) := by
    rw [HayateCube.restrict_eq,HayateOpening.final_cube _ _ (by simp)]
    simp [weights,List.drop_eq_nil_of_le]
  simp only [Bank.total,bank,Bank.restrict,pow_zero,Finset.sum_range_one,ew,lastValue,
    combine,mul_sum,products,children]
  apply sum_congr rfl
  intro i _
  ring

structure Proof (j k : ℕ) where
  msg : Msgs k
  child : Pairs j

structure Coins (k : ℕ) where
  alpha : K
  rho : Point k
  mu : K

def Coins.point (c : Coins k) : Point (k+1) := Fin.cons c.mu c.rho

abbrev budget (k : ℕ) := [false] ++ (List.replicate k false ++ [false])

namespace Proof

variable (p : Pool I) (s : Proof (j+1) k) (r : Point k) (cur : Claims (j+1))
  (v : I → Level (j+1))

def verify (c : Coins k) :=
  HayateCubic.checks k s.msg c.rho (combine cur c.alpha) (lastValue r c.rho c.alpha s.child)

def play (jobs : j ≤ 2^53) : Script (Coins k) (budget k) :=
  (p.ask (fun i => trap (read (parent (v i)) r - cur))
    (fun _ _ => (WhirAuxLinear.count _).trans jobs)).bind fun a =>
  (HayateCubic.draw p k s.msg (fun i => bank r a (v i))).bind fun x =>
  (p.ask (fun i => loss (children (v i) x) s.child)
    (fun _ _ => (loss_count _ _).trans (by decide))).map fun z => ⟨a,x,z⟩

theorem recover {jobs : j ≤ 2^53} {c : Coins k} (safe : Safe log)
    (run : Runs log (play p s r cur v jobs) c) (ok : s.verify r cur c)
    {i : I} (hi : i ∈ p.list)
    (next : read (v i) c.point = mix s.child c.mu) :
    read (parent (v i)) r = cur := by
  obtain ⟨a,ha,rem⟩ := run.bind
  obtain ⟨x,hx,rem'⟩ := rem.bind
  obtain ⟨z,hz,rfl⟩ := rem'.map
  have eq : children (v i) x = s.child := by
    by_contra ne
    exact p.clean _ _ safe hz hi ⟨ne,(read_children (v i) x z).symm.trans next⟩
  have h := HayateCubic.recover p _ _ safe hx ok hi
    (show ((bank r a (v i)).restrict (List.ofFn x)).total 0 =
      lastValue r x a s.child from (last r x a (v i)).trans (by rw [eq]))
  change (bank r a (v i)).total k = combine cur a at h
  rw [first] at h
  exact sub_eq_zero.mp (funext (WhirAuxLinear.recover _ _ (p.clean _ _ safe ha hi)
    (by rw [WhirSharedSumcheck.difference,sub_eq_zero]; exact h)))

end Proof
end
end FormalProof4FHE.HasteBoots.HayateProductLayer

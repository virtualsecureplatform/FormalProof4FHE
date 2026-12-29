module
public import FormalProof4FHE.HasteBoots.HayateRowTests

@[expose] public section
/-!
# Two DEEP points followed by LiftWHIR

The first DEEP answer fixes at most one joint candidate outside the
collision event. After receipt of both answers the verifier draws
one scalar per physical row and two further mixing scalars. The
backward proof recovers all three claims on the same tuple.
-/
namespace FormalProof4FHE.HasteBoots.HayateLifted

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateQuantumFold (scalar)
open HayateBundles HayateChecks HayateWhir HayateSumcheck
open HayateCandidates (Row row evaluate)
open WhirAgreement (mix)
open WhirBooleanRows (weight table)
open Polynomial Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

structure Data (r : ℕ) where
  w : Row
  values : Fin r → K
  z : Tape
  first : Fin r → K
  z' : Tape
  second : Fin r → K

variable {n d r : ℕ}

theorem mix_weight (d : ℕ) (w : Row) (u : Tuple r) (t : Fin r → K) :
    weight d w (mix u t) = mix (fun i => weight d w (u i)) t := by
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]

theorem mix_sub (x y t : Fin r → K) : mix (x-y) t = mix x t - mix y t := by
  simp only [mix,LinearMap.coe_mk,AddHom.coe_mk,Pi.sub_apply,smul_sub,sum_sub_distrib]

theorem add_weight (d : ℕ) (p : K[X]) (w w' : Row) (g : K) :
    weight d (fun i => w i + g * w' i) p = weight d w p + g * weight d w' p := by
  change WhirBooleanRows.dot d _ _ = WhirBooleanRows.dot d _ _ + g * WhirBooleanRows.dot d _ _
  simp only [WhirBooleanRows.dot, mul_add, sum_add_distrib, mul_sum]
  simp only [mul_left_comm]

namespace Data
variable (b : Data r)

def weights (d : ℕ) : Fin 3 → Row :=
  ![b.w,table (scalar b.z) d,table (scalar b.z') d]

def answers : Fin 3 → Fin r → K := ![b.values,b.first,b.second]

def gaps (d : ℕ) : HayateRowTests.Gaps r := fun u i =>
  (fun j => weight d (b.weights d i) (u j)) - b.answers i

def combined (d : ℕ) (t : Fin r → K) (g h : K) : Claim :=
  ⟨fun j => b.weights d 0 j + g * b.weights d 1 j + h * b.weights d 2 j,
    mix (b.answers 0) t + g * mix (b.answers 1) t + h * mix (b.answers 2) t⟩

theorem equation (d : ℕ) (u : Tuple r) (t : Fin r → K) (g h : K) :
    let err := HayateRowTests.total (b.gaps d) t u
    err 0 + g * err 1 + h * err 2 =
      weight d (b.combined d t g h).weights (mix u t) - (b.combined d t g h).sigma := by
  simp only [combined,add_weight]
  simp only [HayateRowTests.total,gaps,mix_sub,mix_weight]
  ring

variable (a : Code n d) (ys : Matrix n r)

def verified (log : Log) (raw : Fin r → Tape) (g h : Tape) :=
  log b.z (draw (a.collision ys)) ∧ log b.z' (draw (a.collision ys)) ∧
  HayateRowTests.checks a ys (b.gaps d) log raw g h ∧
  Chain log (b.combined d (scalar ∘ raw) (scalar g) (scalar h)) (a.book (mix ys (scalar ∘ raw)))

def firstReply (u : Tuple r) := ∀ j, (u j).eval (scalar b.z) = b.first j

def resolved (u : Tuple r) :=
  u ∈ a.list ys ∧ (∀ j, weight d b.w (u j) = b.values j) ∧
    b.firstReply u ∧ ∀ j, (u j).eval (scalar b.z') = b.second j

variable {log : Log} {raw : Fin r → Tape} {g h : Tape}

theorem recover (safe : Safe log) (pass : b.verified a ys log raw g h) :
    ∃ u, b.resolved a ys u := by
  obtain ⟨-, -,seen,history⟩ := pass
  obtain ⟨p,hp,ok⟩ := HayateWhir.recover safe history
  obtain ⟨u,hu,rfl⟩ := HayateRowTests.pull _ _ _ safe seen hp
  have eq := HayateRowTests.recover _ _ _ safe seen hu
    ((b.equation _ u _ _ _).trans (sub_eq_zero.mpr ok))
  have valid (i : Fin 3) (j : Fin r) : weight d (b.weights d i) (u j) = b.answers i j :=
    sub_eq_zero.mp (eq i j)
  have degree := ((a.mem ys _).mp hu).1
  refine ⟨u,hu,valid 0,fun j => ?_,fun j => ?_⟩
  · rw [← evaluate (u j) (degree j)]
    exact valid 1 j
  · rw [← evaluate (u j) (degree j)]
    exact valid 2 j

/-- Uniqueness depends only on the first point and reply. -/
theorem fixed (safe : Safe log) (seen : log b.z (draw (a.collision ys)))
    {u v : Tuple r} (hu : u ∈ a.list ys) (hv : v ∈ a.list ys)
    (h : b.firstReply u) (h' : b.firstReply v) : u = v := by
  by_contra ne
  exact safe.scalar seen ⟨u,v,(a.mem _ _).mp hu,(a.mem _ _).mp hv,ne,
    funext (fun j => (h j).trans (h' j).symm)⟩

theorem unique (safe : Safe log) (pass : b.verified a ys log raw g h) :
    ∃! u, b.resolved a ys u := by
  obtain ⟨u,hu⟩ := b.recover _ _ safe pass
  exact ⟨u,hu,fun v hv => b.fixed _ _ safe pass.1 hv.1 hu.1 hv.2.2.1 hu.2.2.1⟩

end Data

end
end FormalProof4FHE.HasteBoots.HayateLifted

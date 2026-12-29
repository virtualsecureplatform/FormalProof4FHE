module
public import FormalProof4FHE.HasteBoots.HayatePacked

@[expose] public section
/-!
# Atomic packed ZeroCheck over the candidate list

The verifier reads the equality vector, then the joint matrix and
row challenges, and finally one eight-lane vector per suffix bit.
The first boundary check and all subsequent adjacent-node checks use
the native message arrays. The EQ terminal is computed publicly.
-/
namespace FormalProof4FHE.HasteBoots.HayateZero

open NativeFields (goldilocksModulus)
open HayateAtomic (F V rare from_uniform Points Coins)
open HayatePacked (Rows Shape nodes)
open HayateCubic (Pool)
open HayateScript HayateChecks
open PackedZeroFirst (Boundary reduce reducedIndices)
open PackedZeroCube (Vanishes onCells firstPolynomials reducedTables)
open PackedZeroOracle (Subclaim)
open OracleComp
open Polynomial
open scoped Classical
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

variable {I J T : Type} {n : ℕ} {log : Log}

abbrev Result (n : ℕ) := Subclaim F 8 n × Prop

def reduced (s : Shape J T) (cap : s.degree ≤ 7) : Shape (J ⊕ Unit) T :=
  ⟨fun t => s.arity t + 1,s.coefficient,reducedIndices s.arity s.indices,s.degree+1,
    by omega,fun t => Nat.add_le_add_right (s.bounded t) 1,Nat.add_le_add_right cap 1⟩

structure Proof (s : Shape J T) (n : ℕ) where
  cap : s.degree ≤ 7
  size : n ≤ 68
  first : Fin 8 → s.Msg
  rest : (reduced s cap).Messages n

variable [Fintype T] (s : Shape J T)

def holds (a : Rows J (n+1)) := Vanishes s.arity s.coefficient s.indices a

def honest (a : Rows J (n+1)) (x : Points n) :=
  firstPolynomials nodes s.arity s.coefficient s.indices a x

def missed (a : Rows J (n+1)) (x : Points n) :=
  ¬ holds s a ∧ Boundary nodes (honest s a x)

theorem points_price (size : n ≤ 68) (a : Rows J (n+1)) : rare (missed s a) := by
  by_cases ok : holds s a
  · exact HayateAtomic.impossible _ (fun _ h => h.1 ok)
  have ne := mt (PackedZeroCube.vanishes_onCells_iff s.arity s.coefficient s.indices a).mp ok
  have h := PackedZeroEquality.boundary_miss_bound nodes s.arity s.coefficient s.indices
    (onCells a) ne
  have same : missed s a = fun x => Boundary nodes (honest s a x) := by
    funext x
    exact propext ⟨And.right,fun h => ⟨ok,h⟩⟩
  rw [same]
  simp only [honest,PackedZeroCube.firstPolynomials_eq]
  exact from_uniform (d := n) (by omega) _ h

namespace Proof

variable {s} (u : Proof s n)

def sent (i : Fin 8) := s.decode (u.first i)

def checked := NativePackedZeroFirst.checkFirst s.enough u.first = true

def claim (c : Coins) := reduce u.sent c.1 c.2

def hidden (a : Rows J (n+1)) (x : Points n) (c : Coins) :=
  u.sent ≠ honest s a x ∧ u.claim c = reduce (honest s a x) c.1 c.2

theorem mixing_price (a : Rows J (n+1)) (x : Points n) : rare (u.hidden a x) := by
  by_cases eq : u.sent = honest s a x
  · exact HayateAtomic.impossible _ (fun _ h => h.1 eq)
  have deg : ∀ i, (honest s a x i).natDegree ≤ s.degreeBound :=
    PackedZeroFirst.polynomial_degree nodes s.arity s.coefficient s.indices
      (fun j bit cell l => a j (bit,cell) l)
      (fun i => PackedEqualityCube.weight (x i)) s.degree s.bounded
  have h := PackedZeroMixing.mixing_bound _ _ _ eq (fun _ => s.degree_le _) deg
  have same : u.hidden a x = fun c => u.claim c = reduce (honest s a x) c.1 c.2 := by
    funext c
    exact propext ⟨And.right,fun h => ⟨eq,h⟩⟩
  rw [same]
  exact from_uniform s.small _ h

theorem previous (a : Rows J (n+1)) (x : Points n) (c : Coins)
    (pass : u.checked) (good : ¬ missed s a x) (clean : ¬ u.hidden a x c)
    (correct : u.claim c = (reduced s u.cap).target (reducedTables nodes a x c)) :
    holds s a := by
  have eq : u.sent = honest s a x := by
    by_contra different
    exact clean ⟨different,correct.trans
      (PackedZeroCube.reducedSum_eq nodes s.arity s.coefficient s.indices a x c)⟩
  have checked : Boundary nodes u.sent :=
    (NativePackedZeroFirst.checkFirst_boundary_iff goldilocksModulus s.capacity
      s.enough u.first).mp pass
  rw [eq] at checked
  exact by_contra fun no => good ⟨no,checked⟩

variable (p : Pool I) (a : I → Rows J (n+1))

def play : Script (Result n) (List.replicate (n+2) false) :=
  (HayateAtomic.play p (HayateAtomic.matrix n) (fun i => missed s (a i))
    (by have := u.size; omega) (fun _ _ => points_price _ u.size _)).bind fun x =>
  (HayateAtomic.play p HayateAtomic.first (fun i => u.hidden (a i) x)
    (by decide) (fun _ _ => u.mixing_price _ x)).bind fun c =>
  ((reduced s u.cap).play p n u.rest (fun i => reducedTables nodes (a i) x c)
    (u.claim c)).map fun out => (⟨x,c,out.1⟩,u.checked ∧ out.2)

theorem recover {r : Result n} (safe : Safe log) (run : Runs log (u.play p a) r)
    (accept : r.2) {i : I} (hi : i ∈ p.list)
    (terminal : r.1.Truthful nodes s.arity s.coefficient s.indices (a i)) :
    holds s (a i) := by
  obtain ⟨x,hx,h1⟩ := run.bind
  obtain ⟨c,hc,h2⟩ := h1.bind
  obtain ⟨out,hout,rfl⟩ := h2.map
  have next := (reduced s u.cap).recover p u.rest
    (fun i => reducedTables nodes (a i) x c) (u.claim c) safe hout accept.2 hi terminal
  exact u.previous (a i) x c accept.1 (HayateAtomic.clean p _ _ _ _ safe hx hi)
    (HayateAtomic.clean p _ _ _ _ safe hc hi) next

theorem checked_sources {r : Result n} (safe : Safe log) (run : Runs log (u.play p a) r)
    (accept : r.2) {i : I} (hi : i ∈ p.list) (values : J → V)
    (check : r.1.check s.arity s.coefficient s.indices values = true)
    (auth : ∀ j, values j = (r.1.query nodes).fold (a i j)) :
    holds s (a i) := by
  rw [funext auth] at check
  exact u.recover p a safe run accept hi
    ((Subclaim.check_folds_iff nodes _ _ _ (a i) r.1).mp check)

end Proof
end
end FormalProof4FHE.HasteBoots.HayateZero

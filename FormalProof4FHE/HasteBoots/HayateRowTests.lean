module
public import FormalProof4FHE.HasteBoots.HayateStream

@[expose] public section
/-!
# Simultaneous tests for the lifted row fold

The same scalar combines the received rows, the original claims and
both sets of DEEP replies. A single event covers the line exception and
all three equations for every possible common tuple. The two following
draws cover cancellation in the two DEEP mixing steps.
-/
namespace FormalProof4FHE.HasteBoots.HayateRowTests

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateQuantumFold (scalar)
open HayateBundles HayateChecks HayateStream
open HayateCandidates.Book (unionRisk union_count)
open HayateSumcheck (either_le)
open WhirAgreement (mix)
open Polynomial Finset
open scoped Classical
noncomputable section

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

abbrev Gaps (r : ℕ) := Tuple r → Fin 3 → Fin r → K

variable {n d r : ℕ} (a : Code n d) (ys : Matrix n r) (e : Gaps r) (t : Fin r → K)

def lose (j : Fin r) (u : Tuple r) (i : Fin 3) :=
  HayateStream.drop (accum (e u i) t j.val) (e u i j)

def risk (j : Fin r) (x : K) :=
  rowRisk a ys t j x ∨ unionRisk (a.list ys) (fun u => unionRisk univ (lose e t j u)) x

theorem count (size : n ≤ 2^21) (j : Fin r) :
    (univ.filter (risk a ys e t j)).card ≤ 2^75 := by
  have aux (u : Tuple r) (_ : u ∈ a.list ys) :
      (univ.filter (unionRisk univ (lose e t j u))).card ≤ 3 := by
    exact (union_count _ _ 1 (fun _ _ => drop_count _ _)).trans (by simp)
  have right := (union_count _ _ _ aux).trans (Nat.mul_le_mul_right _ (a.length ys))
  exact (either_le _ _ _ (fun _ h => h)).trans
    ((Nat.add_le_add (row_count a ys t size j) right).trans (by decide))

def test (size : n ≤ 2^21) (j : Fin r) : Test :=
  Test.field _ ((count a ys e t size j).trans (by decide))

def total (u : Tuple r) (i : Fin 3) := mix (e u i) t

def first := unionRisk (a.list ys)
  (fun u => HayateStream.drop (total e t u 0) (total e t u 1))

def second (g : K) := unionRisk (a.list ys)
  (fun u => HayateStream.drop (total e t u 0 + g * total e t u 1) (total e t u 2))

theorem first_count : (univ.filter (first a ys e t)).card ≤ 2^35 :=
  (union_count _ _ 1 (fun _ _ => drop_count _ _)).trans (by simpa using a.length ys)

theorem second_count (g : K) : (univ.filter (second a ys e t g)).card ≤ 2^35 :=
  (union_count _ _ 1 (fun _ _ => drop_count _ _)).trans (by simpa using a.length ys)

def firstTest : Test := Test.field _ ((first_count a ys e t).trans (by decide))

def secondTest (g : K) : Test := Test.field _ ((second_count a ys e t g).trans (by decide))

def pointTest (small : d ≤ 18) : Test :=
  Test.field (a.collision ys) (by
    have h := a.collisions ys
    have le := Nat.mul_le_mul_right (((2:ℕ)^35)^2)
      (Nat.pow_le_pow_right (by decide : 0 < 2) small)
    omega)

variable {log : Log} {raw : Fin r → Tape} {g h : Tape}

def checks (log : Log) (raw : Fin r → Tape) (g h : Tape) :=
  (∀ j, log (raw j) (draw (risk a ys e (scalar ∘ raw) j))) ∧
  log g (draw (first a ys e (scalar ∘ raw))) ∧
  log h (draw (second a ys e (scalar ∘ raw) (scalar g)))

theorem pull (safe : Safe log) (seen : checks a ys e log raw g h)
    {p : K[X]} (hp : p ∈ (a.book (mix ys (scalar ∘ raw))).list) :
    ∃ u ∈ a.list ys, p = mix u (scalar ∘ raw) :=
  HayateStream.recover _ _ _ (fun j hit => safe.scalar (seen.1 j) (Or.inl hit)) hp

theorem recover (safe : Safe log) (seen : checks a ys e log raw g h)
    {u : Tuple r} (hu : u ∈ a.list ys)
    (eq : total e (scalar ∘ raw) u 0 + scalar g * total e (scalar ∘ raw) u 1 +
      scalar h * total e (scalar ∘ raw) u 2 = 0) : ∀ i j, e u i j = 0 := by
  obtain ⟨lhs,two⟩ := HayateStream.split (fun hit => safe.scalar seen.2.2 ⟨u,hu,hit⟩) eq
  obtain ⟨zero,one⟩ := HayateStream.split (fun hit => safe.scalar seen.2.1 ⟨u,hu,hit⟩) lhs
  intro i
  have last : total e (scalar ∘ raw) u i = 0 := by
    fin_cases i
    · exact zero
    · exact one
    · exact two
  exact values (e u i) (scalar ∘ raw)
    (fun j hit => safe.scalar (seen.1 j) (Or.inr ⟨u,hu,i,mem_univ _,hit⟩)) last

/-- Each test can be decoded before the corresponding response. -/
theorem risk_prefix (t' : Fin r → K) (j : Fin r) (agree : ∀ i, i.val < j.val → t i = t' i) :
    risk a ys e t j = risk a ys e t' j := by
  have eq {W : Type} [AddCommGroup W] [Module K W] (v : Fin r → W) :
      accum v t j.val = accum v t' j.val := by
    apply sum_congr rfl
    intro i _
    split
    · next h => rw [agree i h]
    · rfl
  have hl (u : Tuple r) : lose e t j u = lose e t' j u := by
    funext i
    unfold lose
    rw [eq]
  funext x
  simp only [risk,rowRisk,hl,eq]

end
end FormalProof4FHE.HasteBoots.HayateRowTests

module
public import FormalProof4FHE.HasteBoots.HayateExpansion

@[expose] public section
/-!
# From a compact bottom-up proof to a nonadaptive opening

A successful grouped proof supplies a path for every requested
position. This implication works even when two different hash inputs
have the same digest. On collision-free databases the VCVio extractor
agrees with every opened raw payload.
-/
namespace FormalProof4FHE.HasteBoots.HayateCompact

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Entry run group parents grouped parent_mem hashed check Verified)
open HayateLeaves (Codec Tree Reply)
open HayateChain (Path Follows present)
open HayatePathCheck (Proof Format)
open HayateExpansion (format parse route expand)
open HayateDatabase (cache)
open Quantum OracleSpec
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

variable {P X : Type} (e : Codec P) {old : Cache} {root : Digest}
    {l b i : ℕ} {m : P} {indices : List ℕ} {aux : List Digest}

theorem climb {xs : List Entry} {d : Digest} (ok : run old root b l xs aux = true)
    (mem : (i/2^l,d) ∈ xs) (prev : route e old i m l d) :
    route e old i m (l+b) root := by
  induction b generalizing l xs d aux with
  | zero =>
    rw [run,decide_eq_true_eq] at ok
    rw [ok.2,List.mem_singleton,Prod.mk.injEq] at mem
    rwa [Nat.add_zero,← mem.2]
  | succ b ih =>
    rw [run] at ok
    split at ok
    · contradiction
    next gs rest hg =>
      split at ok
      · contradiction
      next ys hy =>
        obtain ⟨p,hp,eq⟩ := grouped hg _ mem
        obtain ⟨v,hv,hit⟩ := parent_mem hy _ hp
        change old (WhirMultiProof.node (l+1) (i/2^l/2) p) = some v at hv
        change (i/2^l/2,v) ∈ ys at hit
        change WhirMultiProof.child p (i/2^l) = d at eq
        rw [Nat.div_div_eq_div_mul,← pow_succ] at hv hit
        rw [show l+(b+1) = l+1+b by omega]
        refine ih ok hit ?_
        rw [route]
        exact ⟨p,hv,by rwa [eq]⟩

theorem routes {v : ℕ → P} (ok : Verified e.encode v old root b indices aux)
    (hi : i ∈ indices) : i < 2^b ∧ route e old i (v i) b root := by
  obtain ⟨leaves,hl,hc⟩ := ok
  rw [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨d,hd,hit⟩ := hashed _ _ hl i hi
  refine ⟨hc.1.2.2.2.2 i hi,?_⟩
  have mem : (i/2^0,d) ∈ indices.zip leaves := by simpa using hit
  simpa only [Nat.zero_add] using climb e hc.2 mem (m := v i) (by rwa [route])

variable (enc : X ↪ Input) (D : Database X Digest)

def positions (b : ℕ) (indices : List ℕ) :=
  Finset.univ.filter fun i : Fin (2^b) => i.val ∈ indices

def answers (b : ℕ) (indices : List ℕ) (v : ℕ → P) : PartialVec (2^b) P :=
  PartialVec.restrict (fun i => v i.val) (positions b indices)

theorem log_iff {v : PartialVec (2^b) P} :
    (∃ pf : Proof X (2^b) (b+1), (format enc e b).accepted root v pf enc D) ↔
    ∀ i m, v i = some m → route e (cache enc D) i.val m b root := by
  constructor
  · rintro ⟨pf,ok⟩ i x hx
    rcases ok i with missing|⟨m,p,hv,_,shape,seen⟩
    · simp [hx] at missing
    rw [hx,Option.some.injEq] at hv
    subst x
    exact (HayateExpansion.decode enc e D shape seen).2
  intro all
  have localPath (i : Fin (2^b)) : ∃ t : Option (Path X (b+1)),
      (v i = none ∧ t = none) ∨ ∃ m p, v i = some m ∧ t = some p ∧
        Follows (parse enc e) (b,i.val) root m p.list ∧ present enc (cache enc D) p.list := by
    cases h : v i with
    | none => exact ⟨none,.inl ⟨rfl,rfl⟩⟩
    | some x =>
      obtain ⟨p,hp⟩ := expand enc e D (all i x h)
      exact ⟨some p,.inr ⟨x,p,rfl,rfl,hp⟩⟩
  choose pf hpf using localPath
  exact ⟨pf,hpf⟩

variable {a : Tree} {z : Reply P}

theorem expanded (ok : a.checked e b (cache enc D) indices z) :
    ∃ pf : Proof X (2^b) (b+1),
      (format enc e b).accepted a.root (answers b indices z.values) pf enc D := by
  rw [log_iff]
  intro j x val
  simp [answers,positions] at val
  rw [← val.2]
  exact (routes e ok val.1).2

theorem checker (ok : a.checked e b (cache enc D) indices z)
    (commit : Format.Commit X P Digest (2^b) (b+1)) :
    ∃ pf, ((format enc e b).checker commit).checkOn D a.root
      (answers b indices z.values) pf = true := by
  obtain ⟨pf,hp⟩ := expanded e enc D ok
  exact ⟨pf,((format enc e b).exact_check _ _ pf commit enc D).mpr hp⟩

theorem recovered (ok : a.checked e b (cache enc D) indices z) (free : D.CollisionFree)
    (hi : i ∈ indices) :
    ∃ j : Fin (2^b), j.val = i ∧
      (HayateConditions.recover enc (format enc e b) a.root D (b+1)).1 j = some (z.values i) := by
  let j : Fin (2^b) := ⟨i,(routes e ok hi).1⟩
  obtain ⟨pf,hp⟩ := expanded e enc D ok
  have equal := (HayateConditions.binding _ _ _ _ free _ _ hp).1
  exact ⟨j,rfl,equal j _ (by simp [answers,positions,j,hi])⟩

end
end FormalProof4FHE.HasteBoots.HayateCompact

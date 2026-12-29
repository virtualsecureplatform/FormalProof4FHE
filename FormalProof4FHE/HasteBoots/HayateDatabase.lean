module
public import FormalProof4FHE.HasteBoots.HayateRoots
public import VCVio.Quantum.Oracle.Compressed.Collision
public import VCVio.Quantum.Oracle.Compressed.Instability

@[expose] public section
/-!
# Extraction labels on one compressed hash database

All native hash inputs share a single finite oracle domain. A label
may expose an arbitrary function of the received words for a fixed
set of commitments. It returns none on a database collision. A fresh
cell can change it only through a stored digest or one of the digests
watched by the extractor. This gives an instability bound without
independent domains for the different trees.
-/
namespace FormalProof4FHE.HasteBoots.HayateDatabase

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open WhirMultiProof (Cache Collision Adds)
open WhirCacheAgreement (Extends)
open Quantum OracleSpec Finset
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 20000
set_option exponentiation.threshold 1024

variable {X A B : Type} {n : ℕ} (enc : X ↪ Input) (D : Database X Digest)

def cache : Cache := fun k => if h : ∃ x, enc x = k then D h.choose else none

theorem atKey (x : X) : cache enc D (enc x) = D x := by
  have h : ∃ z, enc z = enc x := ⟨x,rfl⟩
  rw [cache,dite_eq_left h,enc.injective h.choose_spec]

theorem entry (k : Input) (y : Digest) :
    cache enc D k = some y ↔ ∃ x, enc x = k ∧ D x = some y := by
  constructor
  · unfold cache
    split
    · next h => exact fun e => ⟨_,h.choose_spec,e⟩
    simp
  rintro ⟨x,rfl,h⟩
  rwa [atKey]

theorem free : D.CollisionFree ↔ ¬ Collision (cache enc D) := by
  constructor
  · rintro ok ⟨a,b,y,h,ha,hb⟩
    obtain ⟨x,rfl,hx⟩ := (entry _ _ _ _).mp ha
    obtain ⟨z,rfl,hz⟩ := (entry _ _ _ _).mp hb
    exact h (congrArg enc (ok _ _ _ hx hz))
  intro ok x z y hx hz
  by_contra ne
  exact ok ⟨enc x,enc z,y,fun h => ne (enc.injective h),
    by rwa [atKey],by rwa [atKey]⟩

variable [DecidableEq X] (x : X) (y : Digest)

theorem grows (fresh : D x = none) :
    Extends (cache enc D) (cache enc (Function.update D x (some y))) := by
  intro k d h
  obtain ⟨z,rfl,hz⟩ := (entry _ _ _ _).mp h
  have ne : z ≠ x := fun e => by subst z; simp [fresh] at hz
  rwa [atKey,Function.update_of_ne ne]

theorem added (t : Finset Digest)
    (h : Adds (cache enc D) (cache enc (Function.update D x (some y))) t) : y ∈ t := by
  obtain ⟨k,d,mem,hf,ho⟩ := h
  obtain ⟨z,rfl,hz⟩ := (entry _ _ _ _).mp hf
  by_cases e : z = x
  · subst z
    rw [Function.update_self,Option.some.injEq] at hz
    rwa [hz]
  rw [Function.update_of_ne e] at hz
  exact (ho ((atKey _ _ _).trans hz)).elim

structure Probe (A : Type) (n : ℕ) where
  read : Cache → A
  watch : Cache → Finset Digest
  bound : ∀ old, (watch old).card ≤ n
  stable : ∀ old final, Extends old final → ¬ Collision old →
    ¬ Adds old final (watch old) → read old = read final

namespace Probe

variable (p : Probe A n)

def map (f : A → B) : Probe B n where
  read old := f (p.read old)
  watch := p.watch
  bound := p.bound
  stable old final le free safe := congrArg f (p.stable old final le free safe)

def pair {m : ℕ} (q : Probe B m) : Probe (A × B) (n+m) where
  read old := (p.read old,q.read old)
  watch old := p.watch old ∪ q.watch old
  bound old := (card_union_le _ _).trans (Nat.add_le_add (p.bound _) (q.bound _))
  stable old final le free safe := by
    apply Prod.ext
    · refine p.stable _ _ le free ?_
      rintro ⟨k,d,mem,hf,ho⟩
      exact safe ⟨k,d,mem_union.mpr (Or.inl mem),hf,ho⟩
    refine q.stable _ _ le free ?_
    rintro ⟨k,d,mem,hf,ho⟩
    exact safe ⟨k,d,mem_union.mpr (Or.inr mem),hf,ho⟩

def weaken {m : ℕ} (le : n ≤ m) : Probe A m where
  read := p.read
  watch := p.watch
  bound old := (p.bound old).trans le
  stable := p.stable

def label (d : Database X Digest) : Option A :=
  if d.CollisionFree then some (p.read (cache enc d)) else none

omit [DecidableEq X] in
theorem some_iff (a : A) :
    p.label enc D = some a ↔ ¬ Collision (cache enc D) ∧ p.read (cache enc D) = a := by
  rw [← free]
  simp [label]

variable [Fintype X]

theorem same (fresh : D x = none) (new : y ∉ D.values) (outside : y ∉ p.watch (cache enc D)) :
    p.label enc (Function.update D x (some y)) = p.label enc D := by
  unfold label
  simp only [Database.collisionFree_update_some_iff fresh new]
  split
  · next h =>
      exact congrArg some (p.stable _ _ (grows enc D x y fresh) ((free enc D).mp h)
        (fun a => outside (added enc D x y _ a))).symm
  rfl

theorem changes (fresh : D x = none) :
    (univ.filter fun y => p.label enc (Function.update D x (some y)) ≠ p.label enc D).card ≤
      D.size + n := by
  refine (card_le_card (t := D.values ∪ p.watch (cache enc D)) ?_).trans
    ((card_union_le _ _).trans (Nat.add_le_add D.card_values_le (p.bound _)))
  intro y h
  by_contra no
  obtain ⟨new,away⟩ := not_or.mp (mt mem_union.mpr no)
  exact (mem_filter.mp h).2 (p.same _ _ _ _ fresh new away)

theorem cardinality : Fintype.card Digest = 2^512 := by
  simp only [Digest,Byte,Fintype.card_fun,Fintype.card_fin]
  norm_num

variable [UniformAnswerMeasure (X →ₒ Digest)]

theorem instability (t : ℕ) :
    Database.instability (p.label enc) t ≤ ((t+n : ℕ) : ℝ≥0∞) / 2^512 := by
  rw [Database.instability_eq_iSup,cardinality,Nat.cast_pow,Nat.cast_ofNat]
  refine iSup_le fun a => iSup_le fun d => iSup_le fun eq => iSup_le fun lt =>
    iSup_le fun z => iSup_le fun fresh => ?_
  subst a
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr ((p.changes enc d z fresh).trans
    (Nat.add_le_add_right lt.le _))) _

theorem real_bound (t : ℕ) :
    (Database.instability (p.label enc) t).toReal ≤ ((t+n : ℕ) : ℝ) / 2^512 := by
  have h := ENNReal.toReal_mono (by finiteness) (p.instability enc t)
  simpa only [ENNReal.toReal_div,ENNReal.toReal_pow,ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] using h

theorem numeric_large {t : ℕ} (ht : t ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40+5) :
    24 * (Database.instability (p.label enc) t).toReal ≤ 1/2^442 := by
  have h : t+n ≤ 2*(2^64+2^40)+(2^40+5) := by omega
  have a : ((t+n : ℕ) : ℝ) ≤ 2*(2^64+2^40)+(2^40+5) := by exact_mod_cast h
  have b := (p.real_bound enc t).trans (div_le_div_of_nonneg_right a (by positivity))
  exact (mul_le_mul_of_nonneg_left b (by norm_num : (0:ℝ) ≤ 24)).trans (by norm_num)

theorem numeric {t : ℕ} (ht : t ≤ 2 * (2^64+2^40)) (hn : n ≤ 2^40) :
    24 * (Database.instability (p.label enc) t).toReal ≤ 1/2^442 :=
  p.numeric_large enc ht (by omega)

end Probe
end
end FormalProof4FHE.HasteBoots.HayateDatabase

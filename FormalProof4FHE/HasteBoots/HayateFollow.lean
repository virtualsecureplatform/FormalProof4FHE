module
public import FormalProof4FHE.HasteBoots.HayateDatabase

@[expose] public section
/-!
# Following hashes in a partial table

An adaptive decoder asks for inputs with specified digests. A
missing input fails the current decoding. A successful decoding is
preserved on every collision-free extension. The number of watched
digests adds along the realized path, independently of the number
of possible continuations.
-/
namespace FormalProof4FHE.HasteBoots.HayateFollow

open NativeRootMessage (Digest)
open InputIndexedOracle (Input)
open WhirMultiProof (Cache Collision Adds)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1050000
set_option maxRecDepth 18000

variable {A B : Type} {n m : ℕ}

def constant (n : ℕ) (x : A) : Probe A n where
  read _ := x
  watch _ := ∅
  bound _ := by simp
  stable _ _ _ _ _ := rfl

def follow (x : Probe A n) (k : A → Probe B m) : Probe B (n+m) where
  read old := (k (x.read old)).read old
  watch old := x.watch old ∪ (k (x.read old)).watch old
  bound old := (card_union_le _ _).trans (Nat.add_le_add (x.bound old) ((k _).bound old))
  stable old final le free safe := by
    have same := x.stable old final le free (by
      rintro ⟨i,d,mem,h,g⟩
      exact safe ⟨i,d,mem_union.mpr (.inl mem),h,g⟩)
    rw [← same]
    apply (k _).stable old final le free
    rintro ⟨i,d,mem,h,g⟩
    exact safe ⟨i,d,mem_union.mpr (.inr mem),h,g⟩

structure Decoder (A : Type) (n : ℕ) extends Probe (Option A) n where
  keeps : ∀ {old final}, Extends old final → ¬ Collision final →
    ∀ {a}, read old = some a → read final = some a

namespace Decoder

def pure (a : A) : Decoder A 0 :=
  ⟨constant _ (some a),fun _ _ _ h => h⟩

def stop (n : ℕ) : Decoder A n :=
  ⟨constant _ none,fun _ _ _ h => h⟩

def fromOption (u : Option A) : Decoder A 0 :=
  ⟨constant _ u,fun _ _ _ h => h⟩

def map (x : Decoder A n) (f : A → B) : Decoder B n where
  toProbe := x.toProbe.map (Option.map f)
  keeps := by
    intro old final le free b ok
    change (x.read old).map f = some b at ok
    obtain ⟨a,yes,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Option.map_eq_some_iff.mpr ⟨a,x.keeps le free yes,rfl⟩

def bind (x : Decoder A n) (f : A → Decoder B m) : Decoder B (n+m) where
  toProbe := follow x.toProbe (fun a => a.elim (constant m none) (fun v => (f v).toProbe))
  keeps := by
    intro old final le free b ok
    change ((x.read old).elim (constant m none) (fun v => (f v).toProbe)).read old = some b at ok
    change ((x.read final).elim (constant m none) (fun v => (f v).toProbe)).read final = some b
    cases h : x.read old with
    | none => simp [h,constant] at ok
    | some a =>
      rw [h] at ok
      rw [x.keeps le free h]
      exact (f a).keeps le free ok

def widen (x : Decoder A n) (h : n ≤ m) : Decoder A m :=
  ⟨x.toProbe.weaken h,x.keeps⟩

variable {old final : Cache}

theorem run {x : Decoder A n} {f : A → Decoder B m} {a : A} {b : B}
    (hx : x.read old = some a) (hf : (f a).read old = some b) :
    (x.bind f).read old = some b := by
  change ((x.read old).elim (constant m none) (fun v => (f v).toProbe)).read old = some b
  rw [hx]
  exact hf

def preimage (d : Digest) (old : Cache) : Option Input :=
  if h : ∃ x, old x = some d then some h.choose else none

theorem resolve (d : Digest) {x : Input} (free : ¬ Collision old) (h : old x = some d) :
    preimage d old = some x := by
  have hit : ∃ z, old z = some d := ⟨x,h⟩
  rw [preimage,dite_eq_left hit]
  exact congrArg some (by_contra (fun ne => free ⟨_,_,_,ne,hit.choose_spec,h⟩))

theorem found (d : Digest) {x : Input} (h : preimage d old = some x) : old x = some d := by
  unfold preimage at h
  split at h
  · next ok => exact Option.some.inj h ▸ ok.choose_spec
  contradiction

theorem unaffected {d : Digest} (le : Extends old final)
    (safe : ¬ Adds old final {d}) : preimage d old = preimage d final := by
  have same : (fun x => old x = some d) = (fun x => final x = some d) := by
    funext x
    exact propext ⟨le x d,fun h => by_contra (fun ne => safe ⟨x,d,mem_singleton_self _,h,ne⟩)⟩
  exact congrArg (fun p : Input → Prop =>
    if h : ∃ x, p x then some h.choose else none) same

def ask (d : Digest) : Decoder Input 1 where
  read := preimage d
  watch _ := {d}
  bound _ := by simp
  stable _ _ le _ safe := unaffected le safe
  keeps le free _ h := resolve d free (le _ _ (found d h))

theorem issued {x : Input} {d : Digest} (free : ¬ Collision old) (h : old x = some d) :
    (ask d).read old = some x := resolve d free h

end Decoder
end
end FormalProof4FHE.HasteBoots.HayateFollow

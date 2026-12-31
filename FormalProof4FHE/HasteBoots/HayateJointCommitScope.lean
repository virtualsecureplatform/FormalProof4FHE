module
public import FormalProof4FHE.HasteBoots.HayateJointScope
public import FormalProof4FHE.HasteBoots.HayateJointResolve

@[expose] public section
/-! Bound the digest probe needed before a circuit challenge.
A visible slot digest first reveals the group descriptor, then the
initial Merkle root. The probe does not use later directory bytes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace Early

open WhirMultiProof (Cache)
open Wire.Registry (retains)

def slotTag (p : Digest × Fin (2^32)) := slotInput p.1 p.2
theorem injective : Function.Injective slotTag := by
  intro x y eq
  obtain ⟨a,b⟩ := slot_inj eq
  exact Prod.ext a b

local instance : Nonempty Shape := ⟨⟨0,0,[]⟩⟩

def treeAt (k : Bytes) := roots (Function.invFun groupInput k).tree
def groupAt (k : Bytes) := Scope.follow (Function.invFun slotTag k).1 treeAt
def footprint (d : Digest) : Scope (2^14+2^21+1+1) := Scope.follow d groupAt

variable {b : Registry} {commit : Digest} {x : Shape} {slot : Fin (2^32)} {s : Finset Digest}

theorem group_eq (d : Digest) (k : Fin (2^32)) :
    groupAt (slotInput d k) = Scope.follow d treeAt := by
  change Scope.follow (Function.invFun slotTag (slotTag (d,k))).1 treeAt = _
  rw [Function.leftInverse_invFun injective]

theorem tree_eq (x : Shape) : treeAt (groupInput x) = roots x.tree := by
  rw [treeAt,Function.leftInverse_invFun group_inj]

theorem kept (h : Bound b commit x slot) (keep : (footprint commit).keys b.cache ⊆ s) :
    Bound (b.cut s) commit x slot ∧ (roots x.tree).keys b.cache ⊆ s := by
  have mem := keep (Scope.inside commit groupAt b.cache)
  have stored : b.cache (slotInput (b.hash (groupInput x)) slot) = some commit :=
    h.slotSeen.trans (congrArg some h.value)
  have sub := subset_trans (Scope.next commit groupAt b.unique stored) keep
  rw [group_eq] at sub
  have g := sub (Scope.inside _ _ _)
  have k := subset_trans (Scope.next _ treeAt b.unique h.group) sub
  rw [tree_eq] at k
  obtain ⟨e,hg⟩ := retains h.group g
  obtain ⟨f,hs⟩ := retains (s := s) h.slotSeen (h.value.symm ▸ mem)
  exact ⟨⟨hg,by rw [e]; exact hs,by rw [e]; exact f.trans h.value⟩,k⟩

structure Preview (t : ℕ) where
  digest : Fin t → Digest
  slot : Fin t → Option (Fin (2^32))

namespace Preview
variable (p : Preview t)

def watch (cap : t ≤ 1024) : Scope (2^32) where
  keys c := univ.biUnion fun j => (footprint (p.digest j)).keys c
  bound c := by
    apply card_biUnion_le.trans
    have h := sum_le_sum (s := univ) fun j _ => (footprint (p.digest j)).bound c
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.trans ((Nat.mul_le_mul_right _ cap).trans (by decide))
  stable old final le free no := by
    apply biUnion_congr rfl
    intro j hj
    apply (footprint (p.digest j)).stable _ _ le free
    rintro ⟨k,h,m,l,e⟩
    exact no ⟨k,h,mem_biUnion.mpr ⟨j,hj,m⟩,l,e⟩

theorem contains (cap : t ≤ 1024) (j : Fin t) (c : Cache) :
    (footprint (p.digest j)).keys c ⊆ (p.watch cap).keys c :=
  fun _ h => mem_biUnion.mpr ⟨j,mem_univ _,h⟩

end Preview
end Early

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

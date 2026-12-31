module
public import FormalProof4FHE.HasteBoots.HayateJointHeader
public import FormalProof4FHE.HasteBoots.HayateSwitchSlice

@[expose] public section
/-! The seed in the second frame names a recorded directory. Retain
both possible initial tree depths for every group before the role and
physical row count have been recovered. Malformed keys and excessive
widths are totalized without increasing the probe budget. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign WhirMultiProof
open NativeRootMessage (Digest)
open WhirCacheAgreement (word_same frozen_same)
set_option maxRecDepth 12000
set_option maxHeartbeats 900000

def tree (r : Digest) (d : ℕ) : Scope (2^(d+1)) where
  keys c := WhirMultiProof.targets c r d
  bound c := (target_bound c r d).trans (Nat.sub_le _ _)
  stable old final le free no := by
    have safe : Safe old final r d := ⟨free,no⟩
    unfold WhirMultiProof.targets
    apply biUnion_congr rfl
    intro h hh
    exact image_congr fun i hi =>
      frozen_same le safe h i (Nat.le_of_lt_succ (mem_range.mp hh)) (mem_range.mp hi)

def roots (r : Digest) := (tree r 13).join (tree r 20)

variable {n : ℕ} {i : Fin 6} {s : Finset Digest} {b : Registry}
    {l : Layout n} {seed : Digest} {parse : Parse}

def grove (l : Layout n) (cap : n ≤ 1024) : Scope (2^32) where
  keys c := univ.biUnion fun g => (roots (l.root g)).keys c
  bound c := by
    apply card_biUnion_le.trans
    have h := sum_le_sum (s := univ) fun g _ => (roots (l.root g)).bound c
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
    exact h.trans ((Nat.mul_le_mul_right _ (l.count_le.trans cap)).trans (by decide))
  stable old final le free no := by
    apply biUnion_congr rfl
    intro g hg
    apply (roots (l.root g)).stable _ _ le free
    rintro ⟨x,t,mem,h,k⟩
    exact no ⟨x,t,mem_biUnion.mpr ⟨g,hg,mem⟩,h,k⟩

def resolveSeed (parse : Parse) (key : Bytes) : Scope (2^32) :=
  match parse key with
  | none => Scope.fixed ∅ (by simp)
  | some ⟨m,layout⟩ =>
    if cap : m ≤ 1024 then grove layout cap else Scope.fixed ∅ (by simp)

def supplement (parse : Parse) (f : Frame) : Scope (2^32+1) :=
  Scope.follow (fromBytes f.data) (resolveSeed parse)

def FirstDepth (i : Fin 6) := (stage i).N.log2 = 13 ∨ (stage i).N.log2 = 20

theorem grove_read (cap : n ≤ 1024) (depth : FirstDepth i)
    (keep : (grove l cap).keys b.cache ⊆ s) :
    l.source i (b.cut s).cache = l.source i b.cache := by
  funext j
  refine congrArg l.assemble (funext fun g => ?_)
  have held : WhirMultiProof.targets b.cache (l.root g) (stage i).N.log2 ⊆ s := by
    intro t ht
    refine keep (mem_biUnion.mpr ⟨g,mem_univ _,mem_union.mpr ?_⟩)
    rcases depth with d|d
    · rw [d] at ht
      exact .inl ht
    · rw [d] at ht
      exact .inr ht
  have eq := (powers i).1
  exact word_same _ _ (subset_cache b.cache s) (restricted_safe b.unique held)
    j.val (j.isLt.trans_eq (by rw [eq,Nat.log2_two_pow]))

theorem registered.restrict (h : registered parse b seed l)
    (cap : n ≤ 1024) (depth : FirstDepth i)
    (keep : (supplement parse ⟨129,List.ofFn seed⟩).keys b.cache ⊆ s) :
    registered parse (b.cut s) seed l ∧ l.source i (b.cut s).cache = l.source i b.cache := by
  simp only [supplement,fromBytes_ofFn] at keep
  obtain ⟨key,seen,read⟩ := h
  refine ⟨⟨key,restrict_iff.mpr ⟨seen,keep (Scope.inside _ _ _)⟩,read⟩,grove_read cap depth ?_⟩
  have sub := subset_trans (Scope.next seed (resolveSeed parse) b.unique seen) keep
  simpa only [resolveSeed,read,dite_eq_left cap] using sub

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

module
public import FormalProof4FHE.HasteBoots.HayateJointPackedReadBanks

@[expose] public section
/-! Every digest input of a successful multi-opening has a hash address, including groups with different physical widths. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign PublicCoin NativeFields
open NativeRootMessage (Digest)
open InputIndexedOracle (Byte)
open HayateGoldSix (K)
open NativeTranscript (utf8)
open Verifier (P)
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024
namespace ByteOracle.Xof.Deferred.Packed.Adaptive.Range
variable {L n d : ℕ} {i : Fin 6} {a : Setup} {p q : Plan K} {tail : Route q}
    {l : Plan.Layout (P a i) q} {s : Cursor} {api : Backend} {f : Feed} {rest : SetupTail}
    {H : Wire.Hash} {keys : List Bytes} {root : Digest}

theorem nodes {level : ℕ} {entries : List WhirMultiProof.Entry} {aux : List Digest}
    (accepted : api.run root d level entries aux = some keys) : writable L keys := by
  induction d generalizing level entries aux keys with
  | zero =>
    rw [Backend.run] at accepted
    split at accepted
    · cases Option.some.inj accepted; simp [writable]
    contradiction
  | succ d ih =>
    cases hg : WhirMultiProof.group entries aux with
    | none => simp [Backend.run,hg] at accepted
    | some g =>
      obtain ⟨gs,rest⟩ := g
      cases hm : api.run root d (level+1) (api.hashLevel (level+1) gs) rest with
      | none => simp [Backend.run,hg,hm] at accepted
      | some tail =>
        simp [Backend.run,hg,hm] at accepted
        subst keys
        refine writable.merge.mpr ⟨list ?_,ih hm⟩
        intro k hk
        obtain ⟨g,_,rfl⟩ := List.mem_map.mp hk
        exact node _ _ _

theorem leaves {opened : ℕ → Column n} {ids : List ℕ} {aux : List Digest}
    (size : n ≤ 1024) (accepted : api.check opened root d ids aux = some keys) :
    writable L keys := by
  by_cases good : d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^d) ∧ 0 < n
  · cases run : api.run root d 0 (ids.zip (api.groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,good,run] at accepted
    | some rest =>
      simp [Backend.check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst keys
      refine writable.merge.mpr ⟨list ?_,nodes run⟩
      intro x hx
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
      exact column _ _ size
  · simp [Backend.check,guard,good] at accepted

theorem group_keys {v : Layout n} {op : v.Openings} {ids : Fin (stage i).draws → Col i}
    (size : n ≤ 1024) (ok : v.authenticate api op ids = some keys) : writable L keys := by
  unfold Layout.authenticate at ok
  dsimp only at ok
  split at ok
  · rename_i all
    rw [← Option.some.inj ok]
    intro x hx
    obtain ⟨xs,mem,found⟩ := List.mem_flatten.mp hx
    obtain ⟨g,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨ys,h⟩ := Option.isSome_iff_exists.mp (all g)
    rw [h] at found
    have le : v.width g ≤ 1024 := (single_le_sum (f := v.width) (fun _ _ => Nat.zero_le _)
      (mem_univ g)).trans (v.total.le.trans size)
    unfold Layout.inspect Backend.authenticate at h
    split at h
    · exact leaves le h _ found
    contradiction
  contradiction

end ByteOracle.Xof.Deferred.Packed.Adaptive.Range

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

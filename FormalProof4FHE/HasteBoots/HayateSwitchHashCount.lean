module
public import FormalProof4FHE.HasteBoots.HayateSwitchExecute

@[expose] public section
/-! The sibling grouping pass never increases the number of active nodes.
Bound the complete list of hash inputs by the number of queried leaves
times one more than the tree depth. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}

open WhirMultiProof (group Entry)
variable {api : Backend} {root : Digest} {keys : List Bytes}


theorem grouped_cost {xs : List Entry} {aux rest : List Digest} {gs : List WhirMultiProof.Group}
    (ok : group xs aux = some (gs,rest)) :
    gs.length ≤ xs.length ∧ 2*gs.length + rest.length = xs.length + aux.length := by
  induction xs,aux using group.induct generalizing gs rest with
  | case1 => simp [group] at ok; simp [← ok.1,← ok.2]
  | case2 => simp [group] at ok
  | case3 x s ss => simp [group] at ok; simp [← ok.1,← ok.2]; omega
  | case4 x y xs aux pair ih =>
    rw [group.eq_def] at ok
    simp only [ite_eq_left pair] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have size := ih run
    simp only [List.length_cons]
    omega
  | case5 x y xs ne => simp [group,ne] at ok
  | case6 x y xs ne s ss ih =>
    rw [group,ite_eq_right ne] at ok
    obtain ⟨⟨tail,left⟩,run,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    have size := ih run
    simp only [List.length_cons] at *
    omega

theorem internal_cost {level : ℕ} {xs : List Entry} {aux : List Digest}
    (accepted : api.run root d level xs aux = some keys) :
    keys.length ≤ d * xs.length ∧ keys.length + 1 = xs.length + aux.length := by
  induction d generalizing level xs aux keys with
  | zero =>
    rw [Backend.run] at accepted
    split at accepted
    · rename_i base
      simp only [Option.some.injEq] at accepted
      simp [← accepted,base.1,base.2]
    contradiction
  | succ d ih =>
    cases hg : group xs aux with
    | none => simp [Backend.run,hg] at accepted
    | some g =>
      obtain ⟨gs,rest⟩ := g
      obtain ⟨bound,pairs⟩ := grouped_cost hg
      cases hm : api.run root d (level+1) (api.hashLevel (level+1) gs) rest with
      | none => simp [Backend.run,hg,hm] at accepted
      | some tail =>
        simp [Backend.run,hg,hm] at accepted
        subst keys
        obtain ⟨cost,count⟩ := ih hm
        have size : (api.hashLevel (level+1) gs).length = gs.length := by
          simp [Backend.hashLevel,Backend.groups_eq,Backend.inputs]
        rw [size] at cost count
        have := cost.trans (Nat.mul_le_mul_left _ bound)
        rw [List.length_append,Backend.inputs,List.length_map,Nat.succ_mul]
        omega

theorem merkle_cost {width : ℕ} {opened : ℕ → Column width} {ids : List ℕ} {aux : List Digest}
    (accepted : api.check opened root d ids aux = some keys) :
    keys.length ≤ (d+1) * ids.length ∧ keys.length + 1 = 2*ids.length + aux.length := by
  by_cases good : d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^d) ∧ 0 < width
  · cases run : api.run root d 0 (ids.zip (api.groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,good,run] at accepted
    | some rest =>
      simp [Backend.check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst keys
      have bound := internal_cost run
      simp only [List.length_zip,Backend.groups_eq,List.length_map,leafInputs,min_self] at bound
      rw [List.length_append,leafInputs,List.length_map,Nat.succ_mul]
      omega
  · simp [Backend.check,guard,good] at accepted

def treeCost (p : Plan K) := (p.n.log2+1)*p.count

theorem opening_cost {fmt : Format p} {op : Sparse} {ids : p.Draws}
    (auth : fmt.authenticate api op root ids = some keys) :
    keys.length ≤ treeCost p := by
  unfold Format.authenticate Backend.authenticate at auth
  split at auth
  · have bound := (merkle_cost auth).1
    rw [position_order,List.length_map,Finset.length_sort] at bound
    exact bound.trans (Nat.mul_le_mul_left _ (picks_card ids))
  contradiction

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeySize

@[expose] public section
/-! Size checks for full trees, grouped authentication and
statement inputs. No assumption is imposed on the lengths of the sparse
symbol and sibling vectors carried by a submitted proof. -/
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

namespace Size
variable {api : Backend} {xs ys : List Bytes} {root : Digest} {rest : SetupTail}


namespace Fits

theorem statement (H : Hash) (st : Statement) (le : st.weights.length ≤ 262144)
    (sm : st.values.length ≤ 262144) : Fits (chronological (st.inputs H)) := by
  have h : Fits (st.inputs H) := by
    apply cons _ (chain_le _ _ (by rw [List.length_ofFn]; decide +kernel))
    apply cons _ (chain_le _ _ (field_le sm))
    rcases st with ⟨setup,root,mode,w,v⟩
    cases mode with
    | direct => exact cons _ (chain_le _ _ (field_le le)) nil
    | chunked =>
      exact cons _ (chain_le _ _ (by rw [List.length_ofFn]; decide +kernel))
        (cons _ (vector_le H le) (block_keys le))
  exact fun k hk => h k ((chronological_perm _).mem_iff.mp hk)

theorem start {r : Route p} (pf : Packet r) (H : Hash) (role : Bool)
    (ok : Proper rest) (sm : Small p) : Fits (pf.start H rest role).queries := by
  refine cons _ (ok _) (statement H (pf.header _) ?_ ?_)
  · simpa only [Packet.header,List.length_map,List.length_ofFn] using sm.1
  simp only [Packet.header,targetsOrder,List.length_map,List.length_ofFn]
  exact sm.2.1.trans (by decide +kernel)

theorem tree (H : Hash) (cols : ℕ → Column m) (sm : m ≤ 96) :
    Fits (Honest.tree H cols d) := by
  intro k hk
  obtain ⟨h,_,mem⟩ := List.mem_flatMap.mp hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  cases d-h with
  | zero => rw [Honest.input,leaf_length]; omega
  | succ h => rw [Honest.input,WhirMultiProof.node_length]; decide +kernel

theorem builder {a : Setup} (H : Hash) (c : Honest.Case a) : Fits (c.calls H) := by
  unfold Honest.Case at c
  cases c with
  | inl t => exact tree H (Honest.columns a 0 t.1) (by decide +kernel)
  | inr t => exact tree H (Honest.columns a 2 t.1) (by decide +kernel)

theorem nodes {d level : ℕ} {entries : List WhirMultiProof.Entry} {aux : List Digest}
    (accepted : api.run root d level entries aux = some xs) : Fits xs := by
  induction d generalizing level entries aux xs with
  | zero =>
    rw [Backend.run] at accepted
    split at accepted
    · cases Option.some.inj accepted; exact nil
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
        subst xs
        have head : Fits (Backend.inputs (level+1) gs) := by
          intro k hk
          obtain ⟨g,_,rfl⟩ := List.mem_map.mp hk
          rw [WhirMultiProof.node_length]; decide +kernel
        exact head.add (ih hm)

theorem leaves {width : ℕ} {opened : ℕ → Column width} {ids : List ℕ} {aux : List Digest}
    (size : width ≤ 96)
    (accepted : api.check opened root d ids aux = some xs) : Fits xs := by
  by_cases good : d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^d) ∧ 0 < width
  · cases run : api.run root d 0 (ids.zip (api.groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,good,run] at accepted
    | some rest =>
      simp [Backend.check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst xs
      have keys : Fits (leafInputs opened ids) := by
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        rw [leaf_length]; omega
      exact keys.add (nodes run)
  · simp [Backend.check,guard,good] at accepted

theorem auth {fmt : Format p} {op : Sparse} {ids : p.Draws}
    (size : fmt.width ≤ 96)
    (h : fmt.authenticate api op root ids = some xs) : Fits xs := by
  unfold Format.authenticate Backend.authenticate at h
  split at h
  · exact leaves size h
  contradiction

end Fits

end Size


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

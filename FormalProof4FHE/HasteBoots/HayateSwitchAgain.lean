module
public import FormalProof4FHE.HasteBoots.HayateSwitchExecute

@[expose] public section
/-! A second backend agreeing only on the queried inputs reruns successful
Merkle checks with the identical hash log. Both backends may implement
the eight-lane batches differently. -/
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
variable {api alt : Backend} {G : Hash} {keys : List Bytes} {root : Digest}


def EqualOn (H G : Hash) (xs : List Bytes) := ∀ x ∈ xs, G x = H x

theorem EqualOn.left {xs ys : List Bytes} (h : EqualOn H G (xs ++ ys)) : EqualOn H G xs :=
  fun x hx => h x (List.mem_append_left _ hx)

theorem EqualOn.right {xs ys : List Bytes} (h : EqualOn H G (xs ++ ys)) : EqualOn H G ys :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem hash_again (h : EqualOn api.hash alt.hash keys) : alt.groups keys = api.groups keys := by
  rw [Backend.groups_eq,Backend.groups_eq]
  exact List.map_congr_left h

theorem nodes_again {level : ℕ} {xs : List WhirMultiProof.Entry} {aux : List Digest}
    (accepted : api.run root d level xs aux = some keys)
    (same : EqualOn api.hash alt.hash keys) : alt.run root d level xs aux = some keys := by
  induction d generalizing level xs aux keys with
  | zero =>
    rw [Backend.run] at accepted ⊢
    exact accepted
  | succ d ih =>
    cases hg : WhirMultiProof.group xs aux with
    | none => simp [Backend.run,hg] at accepted
    | some g =>
      obtain ⟨gs,rest⟩ := g
      cases hm : api.run root d (level+1) (api.hashLevel (level+1) gs) rest with
      | none => simp [Backend.run,hg,hm] at accepted
      | some tail =>
        simp [Backend.run,hg,hm] at accepted
        subst keys
        have step : alt.hashLevel (level+1) gs = api.hashLevel (level+1) gs := by
          rw [Backend.hashLevel,Backend.hashLevel,hash_again same.left]
        simp [Backend.run,hg,step,ih hm same.right]

theorem leaves_again {width : ℕ} {opened : ℕ → Column width} {ids : List ℕ} {aux : List Digest}
    (accepted : api.check opened root d ids aux = some keys)
    (same : EqualOn api.hash alt.hash keys) : alt.check opened root d ids aux = some keys := by
  by_cases good : d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^d) ∧ 0 < width
  · cases run : api.run root d 0 (ids.zip (api.groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,good,run] at accepted
    | some rest =>
      simp [Backend.check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst keys
      have again := nodes_again run same.right
      simp [Backend.check,guard,good,hash_again same.left,again]
      rw [ite_eq_left good.2.2.2.1]; rfl
  · simp [Backend.check,guard,good] at accepted

theorem authenticate_again {op : Sparse} {fmt : Format p} {ids : p.Draws}
    (accepted : fmt.authenticate api op root ids = some keys)
    (same : EqualOn api.hash alt.hash keys) : fmt.authenticate alt op root ids = some keys := by
  unfold Format.authenticate Backend.authenticate at accepted ⊢
  split at accepted
  · rw [ite_eq_left (by assumption)]
    exact leaves_again accepted same
  contradiction

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

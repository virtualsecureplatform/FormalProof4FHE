module
public import FormalProof4FHE.HasteBoots.HayateSwitchScope
public import FormalProof4FHE.HasteBoots.HayateSwitchReads

@[expose] public section
/-! All candidate tree depths can be inspected without knowing the role
or the stage. Retaining the digests in their union preserves every
committed column, including columns that decode to the fallback value. -/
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
open WhirMultiProof (target_mem target_bound)
open WhirCacheAgreement (frozen_same word_same)

def forest (r : Digest) : Scope (21 * 2^21) where
  keys c := (range 21).biUnion fun d => WhirMultiProof.targets c r d
  bound c := by
    apply card_biUnion_le.trans
    have le (d : ℕ) (hd : d ∈ range 21) : (WhirMultiProof.targets c r d).card ≤ 2^21 := by
      have := mem_range.mp hd
      exact (target_bound c r d).trans ((Nat.sub_le _ _).trans
        (Nat.pow_le_pow_right (by decide) (by omega)))
    simpa using sum_le_sum le
  stable old final le free no := by
    apply biUnion_congr rfl
    intro d hd
    have safe : Safe old final r d := by
      refine ⟨free,?_⟩
      rintro ⟨x,t,mem,h,g⟩
      exact no ⟨x,t,mem_biUnion.mpr ⟨d,hd,mem⟩,h,g⟩
    unfold WhirMultiProof.targets
    apply biUnion_congr rfl
    intro h hh
    exact image_congr fun i hi =>
      frozen_same le safe h i (Nat.le_of_lt_succ (mem_range.mp hh)) (mem_range.mp hi)

variable {s : Finset Digest} {r : Digest} {d : ℕ}


theorem restricted_resolve {A : Type} (encode : A → InputIndexedOracle.Input) (defaultValue : A) {key : Digest}
    (mem : key ∈ s) :
    WhirMultiProof.resolve (restrictTo old s) encode defaultValue key =
      WhirMultiProof.resolve old encode defaultValue key := by
  have same : (fun x => restrictTo old s (encode x) = some key) =
      (fun x => old (encode x) = some key) := by
    funext x
    simp [restrict_iff,mem]
  exact congrArg (fun P : A → Prop => if h : ∃ x, P x then h.choose else defaultValue) same

theorem restricted_target (kept : WhirMultiProof.targets old r d ⊆ s)
    (h i : ℕ) (le : h ≤ d) (lt : i < 2^h) :
    WhirMultiProof.frozen (restrictTo old s) r d h i = WhirMultiProof.frozen old r d h i := by
  induction h generalizing i with
  | zero => rfl
  | succ h ih =>
    rw [pow_succ] at lt
    have enough : i/2 < 2^h := by omega
    rw [WhirMultiProof.frozen,WhirMultiProof.frozen,ih _ (by omega) enough]
    have key := kept (target_mem (by omega : h ≤ d) enough)
    rw [restricted_resolve _ _ key]

theorem restricted_safe (free : ¬Collision old) (kept : WhirMultiProof.targets old r d ⊆ s) :
    Safe (restrictTo old s) old r d := by
  refine ⟨restricted_free _ free,?_⟩
  rintro ⟨x,t,mem,h,g⟩
  obtain ⟨j,hj,mem⟩ := mem_biUnion.mp mem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  have lt := mem_range.mp hi
  apply g
  refine restrict_iff.mpr ⟨h,?_⟩
  rw [restricted_target kept j i le lt]
  exact kept (target_mem le lt)

theorem forest_safe (free : ¬Collision old) (kept : (forest r).keys old ⊆ s) (cap : d ≤ 20) :
    Safe (restrictTo old s) old r d :=
  restricted_safe free fun _ h => kept (mem_biUnion.mpr ⟨d,mem_range.mpr (by omega),h⟩)
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

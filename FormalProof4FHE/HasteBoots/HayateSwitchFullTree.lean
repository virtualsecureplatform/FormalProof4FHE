module
public import FormalProof4FHE.HasteBoots.HayateSwitchTrace

@[expose] public section
/-! Full commitments use the same leaf format and level/index encoding as
the sparse verifier. Every column of a logged honest tree can be read
from any collision-free database containing its calls. -/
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
namespace Honest


open WhirMultiProof (node child target_mem resolve_eq node_inj)
variable {width : ℕ}


def input (H : Hash) (cols : ℕ → Column width) : ℕ → ℕ → Bytes
  | 0,i => leaf i (cols i)
  | h+1,i => node (h+1) i (H (input H cols h (2*i)),H (input H cols h (2*i+1)))

def root (H : Hash) (cols : ℕ → Column width) (d : ℕ) := H (input H cols d 0)

/-- All preimages, enumerated top-down for the membership argument. -/
def tree (H : Hash) (cols : ℕ → Column width) (d : ℕ) :=
  (List.range (d+1)).flatMap fun h => (List.range (2^h)).map (input H cols (d-h))

theorem length (H : Hash) (cols : ℕ → Column width) (d : ℕ) :
    (tree H cols d).length + 1 = 2^(d+1) := by
  have sum (k : ℕ) : ((List.range k).map fun i => (2:ℕ)^i).sum + 1 = 2^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ,List.map_append,List.sum_append,pow_succ]
      simp only [List.map_singleton,List.sum_singleton]
      omega
  simp only [tree,List.length_flatMap,List.length_map,List.length_range]
  exact sum _

theorem silent (H : Hash) (cols : ℕ → Column width) (d : ℕ) : Trace (tree H cols d) [] := by
  apply Trace.quiet
  intro x hx
  obtain ⟨h,_,mem⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  cases d-h with
  | zero => exact Trace.leaf_key _ _
  | succ n => exact Trace.node_key _ _ _

def Stored (b : Registry) (H : Hash) (xs : List Bytes) :=
  ∀ x ∈ xs, b.cache x = some (H x)

variable {cols : ℕ → Column width} {h i : ℕ}

theorem stored (log : Stored b H (tree H cols d)) (le : h ≤ d) (lt : i < 2^h) :
    b.cache (input H cols (d-h) i) = some (H (input H cols (d-h) i)) :=
  log _ (List.mem_flatMap.mpr ⟨h,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨i,List.mem_range.mpr lt,rfl⟩⟩)

theorem resolve (log : Stored b H (tree H cols d)) (le : h ≤ d) (lt : i < 2^h) :
    WhirMultiProof.frozen b.cache (root H cols d) d h i = H (input H cols (d-h) i) := by
  induction h generalizing i with
  | zero =>
    have : i = 0 := by simpa using lt
    subst i; rfl
  | succ h ih =>
    have lh : h ≤ d := by omega
    have li : i/2 < 2^h := by rw [pow_succ] at lt; omega
    have prev := ih lh li
    have mem := target_mem (old := b.cache) (root := root H cols d) lh li
    rw [prev] at mem
    have know := stored log lh li
    have e : d-h = d-(h+1)+1 := by omega
    rw [e,input] at know mem
    rw [WhirMultiProof.frozen,prev,e,input]
    rw [resolve_eq (safe_self b _ _) (node_inj _ _) _ _ mem know]
    rw [WhirMultiProof.child]
    split
    · rw [show 2*(i/2) = i by omega]
    · rw [show 2*(i/2)+1 = i by omega]

theorem read (log : Stored b H (tree H cols d)) (lt : i < 2^d) :
    Backend.frozen width b.cache (root H cols d) d i = cols i := by
  have mem := target_mem (old := b.cache) (root := root H cols d) (le_refl d) lt
  have know := stored log le_rfl lt
  rw [resolve log le_rfl lt,Nat.sub_self,input] at mem
  rw [Nat.sub_self,input] at know
  rw [Backend.frozen,WhirMultiProof.word,resolve log le_rfl lt,Nat.sub_self,input]
  exact resolve_eq (safe_self b _ _) (leaf_inj _) _ _ mem know

end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

module
public import FormalProof4FHE.HasteBoots.HayateSwitchSparse

@[expose] public section
/-! Position-bound projected columns. A successful sparse authentication reads the original oracle under the frozen-cache condition. -/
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

open WhirMultiProof (hashLeaves Verified Safe word)
variable {width : ℕ}

abbrev Column (width : ℕ) := Fin width → Raw

def leaf (i : ℕ) (v : Column width) : Input :=
  utf8 "PRS-col1" ++ littleEndian 8 i ++ littleEndian 8 width ++ array raw v

theorem leaf_length (i : ℕ) (v : Column width) : (leaf i v).length = 24 + width*8 := by
  have tag : (utf8 "PRS-col1").length = 8 := by decide +kernel
  simp only [leaf,List.length_append,tag,TranscriptFrame.littleEndian_length,array_len _ raw_len]

theorem leaf_inj (i : ℕ) : Function.Injective (leaf (width := width) i) :=
  fun _ _ h => array_inj raw_len raw_inj (List.append_cancel_left h)

def leafInputs (opened : ℕ → Column width) (ids : List ℕ) :=
  ids.map fun i => leaf i (opened i)

def symbols (opened : ℕ → Column width) (ids : List ℕ) := ids.flatMap fun i => List.ofFn (opened i)

theorem symbols_length (opened : ℕ → Column width) (ids : List ℕ) :
    (symbols opened ids).length = width * ids.length := by
  induction ids with
  | nil => simp [symbols]
  | cons i ids ih =>
    unfold symbols at *
    rw [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons,Nat.mul_succ,add_comm]

namespace Backend
variable (b : Backend) (opened : ℕ → Column width)


def check (root : Digest) (depth : ℕ) (ids : List ℕ) (aux : List Digest) :
    Option (List Input) := do
  guard (depth ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^depth) ∧ 0 < width)
  let leaves := leafInputs opened ids
  let trace ← b.run root depth 0 (ids.zip (b.groups leaves)) aux
  return leaves ++ trace

theorem leaves_eq {final : Cache} (ids : List ℕ)
    (seen : b.Seen final (leafInputs opened ids)) :
    hashLeaves leaf opened final ids = some (b.groups (leafInputs opened ids)) := by
  rw [groups_eq]
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have h := seen _ List.mem_cons_self
    have tail := ih (fun x hx => seen x (List.mem_cons_of_mem _ hx))
    simp only [leafInputs,List.map_cons] at h tail ⊢
    rw [hashLeaves,h]
    simp [tail]

theorem verified {final : Cache} {root : Digest} {depth : ℕ}
    {ids : List ℕ} {aux : List Digest} {trace : List Input}
    (accepted : b.check opened root depth ids aux = some trace)
    (seen : b.Seen final trace) :
    Verified leaf opened final root depth ids aux := by
  by_cases good : depth ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
      (∀ i ∈ ids, i < 2^depth) ∧ 0 < width
  · cases run : b.run root depth 0 (ids.zip (b.groups (leafInputs opened ids))) aux with
    | none => simp [check,guard,good,run] at accepted
    | some rest =>
      simp [check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst trace
      refine ⟨_,b.leaves_eq opened ids seen.left,?_⟩
      rw [WhirMultiProof.check,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨good.1,good.2.1,by simp [b.groups_eq,leafInputs],good.2.2.1,good.2.2.2.1⟩,
        b.run_ok run seen.right⟩
  · simp [check,guard,good] at accepted

def frozen (width : ℕ) (old : Cache) (root : Digest) (depth : ℕ) :=
  word (leaf (width := width)) 0 old root depth

theorem reads {old final : Cache} {root : Digest} {depth : ℕ}
    {ids : List ℕ} {aux : List Digest} {trace : List Input}
    (accepted : b.check opened root depth ids aux = some trace)
    (seen : b.Seen final trace) (safe : Safe old final root depth) :
    ∀ i ∈ ids, frozen width old root depth i = opened i :=
  WhirMultiProof.binding leaf opened _ leaf_inj safe (b.verified opened accepted seen)

end Backend

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

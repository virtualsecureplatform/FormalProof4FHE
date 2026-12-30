module
public import FormalProof4FHE.HasteBoots.HayateSwitchLeaves

@[expose] public section
/-! The checked length and strictly increasing query order account for every wire symbol exactly once. -/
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

variable {width : ℕ}

def unpack (width : ℕ) (ids : List ℕ) (xs : List Raw) (i : ℕ) : Column width :=
  fun j => xs[width * ids.idxOf i + j.val]?.getD 0


theorem symbols_at (f : ℕ → Column width) (ids : List ℕ) {i : ℕ} (hi : i ∈ ids) (j : Fin width) :
    (symbols f ids)[width * ids.idxOf i + j.val]? = some (f i j) := by
  induction ids with
  | nil => contradiction
  | cons a ids ih =>
    rw [symbols,List.flatMap_cons]
    by_cases h : a = i
    · subst a
      simp [List.getElem?_append_left (show j.val < (List.ofFn (f i)).length by simp),j.isLt]
    rw [List.idxOf_cons_ne _ h,Nat.mul_succ,List.getElem?_append_right
      (by rw [List.length_ofFn]; omega),List.length_ofFn,
      show width * ids.idxOf i + width + j.val - width = width * ids.idxOf i + j.val by omega]
    exact ih ((List.mem_cons.mp hi).resolve_left (Ne.symm h))

theorem unpack_symbols (f : ℕ → Column width) (ids : List ℕ) {i : ℕ} (hi : i ∈ ids) :
    unpack width ids (symbols f ids) i = f i := by
  funext j
  rw [unpack,symbols_at _ _ hi]
  rfl

theorem symbols_unpack {ids : List ℕ} {xs : List Raw} (ordered : ids.Pairwise (· < ·))
    (size : width * ids.length = xs.length) (pos : 0 < width) :
    symbols (unpack width ids xs) ids = xs := by
  apply List.ext_getElem ((symbols_length _ _).trans size)
  intro k ha hb
  have within : k/width < ids.length := by
    rw [Nat.div_lt_iff_lt_mul pos,mul_comm, size]
    exact hb
  let j : Fin width := ⟨k%width,Nat.mod_lt _ pos⟩
  have eq : width * ids.idxOf ids[k/width] + j.val = k := by
    rw [ordered.nodup.idxOf_getElem]
    exact (add_comm _ _).trans (Nat.mod_add_div _ _)
  have get := symbols_at (unpack width ids xs) ids (List.getElem_mem within) j
  rw [eq,List.getElem?_eq_getElem ha] at get
  unfold unpack at get
  rw [eq,List.getElem?_eq_getElem hb] at get
  exact Option.some.inj get

namespace Backend
variable (b : Backend)

def authenticate (width : ℕ) (root : Digest) (depth : ℕ) (ids : List ℕ)
    (xs : List Raw) (aux : List Digest) : Option (List Input) :=
  if width * ids.length = xs.length then b.check (unpack width ids xs) root depth ids aux
    else none

theorem flat_reads {old final : Cache} {root : Digest} {depth : ℕ}
    {ids : List ℕ} {xs : List Raw} {aux : List Digest} {trace : List Input}
    (accepted : b.authenticate width root depth ids xs aux = some trace)
    (seen : b.Seen final trace) (safe : WhirMultiProof.Safe old final root depth) :
    xs = symbols (frozen width old root depth) ids ∧
    ∀ i ∈ ids, unpack width ids xs i = frozen width old root depth i := by
  unfold authenticate at accepted
  split at accepted
  · rename_i size
    have ok := b.reads _ accepted seen safe
    have good : depth ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
        (∀ i ∈ ids, i < 2^depth) ∧ 0 < width := by
      by_contra neg
      simp [check,guard,neg] at accepted
    refine ⟨?_,fun i hi => (ok i hi).symm⟩
    refine (symbols_unpack good.2.2.1 size good.2.2.2.2).symm.trans ?_
    unfold symbols
    rw [List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    exact List.map_congr_left fun i hi => congrArg List.ofFn (ok i hi).symm
  contradiction

end Backend

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

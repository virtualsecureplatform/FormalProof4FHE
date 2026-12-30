module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuffer
public import FormalProof4FHE.HasteBoots.HayateSwitchSchedules

@[expose] public section
/-! Sorted positions, low-bit-first equality weights and lane decoding at authenticated columns. -/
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

open NativeFields
open WhirMultiProof (baseValue Safe)
variable {E : Type} [Field E] [Algebra Goldilocks E] {n t d width : ℕ}

def positions (ids : Fin t → Fin n) : List ℕ :=
  ((List.ofFn ids).map Fin.val).mergeSort.dedup

theorem mem_positions (ids : Fin t → Fin n) (i : Fin n) :
    i.val ∈ positions ids ↔ i ∈ picks ids := by
  simp [positions,List.mem_mergeSort,List.mem_ofFn,picks,Fin.val_inj]

def baseColumn (v : Column (2^d)) : Bits d → E :=
  fun r => algebraMap Goldilocks E (baseValue (v ((bitIndex d).symm r)))

def extColumn (basis : Basis (Fin 6) Goldilocks E) (v : Column (2^d * 6)) : Bits d → E :=
  fun r => basis.equivFun.symm fun i =>
    baseValue (v (finProdFinEquiv ((bitIndex d).symm r,i)))

theorem ext_lane (basis : Basis (Fin 6) Goldilocks E) (v : Column (2^d * 6))
    (r : Fin (2^d)) (i : Fin 6) :
    basis.equivFun (extColumn basis v (bits r)) i =
      baseValue (v ⟨r.val * 6 + i.val,by omega⟩) := by
  change basis.equivFun (extColumn basis v (bitIndex d r)) i = _
  rw [extColumn,LinearEquiv.apply_symm_apply,Equiv.symm_apply_apply]
  simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]

def values (γ : Fin d → E) (dec : Column width → Bits d → E) (v : Column width) :=
  ∑ j : Fin (2^d), eqWeight γ (bits j) * dec v (bits j)


omit [Algebra Goldilocks E] in
theorem values_eq (γ : Fin d → E) (dec : Column width → Bits d → E) (v : Column width) :
    values γ dec v = combine γ (dec v) := (bitIndex d).sum_comp (fun i => eqWeight γ i * dec v i)

namespace Backend
variable {b : Backend} {old final : Cache} {root : Digest} {depth : ℕ}
    {xs : List Raw} {aux : List Digest} {trace : List InputIndexedOracle.Input}

def oracle (dec : Column width → Bits d → E) (old : Cache) (root : Digest)
    (depth : ℕ) : Table (Fin n) d E :=
  fun i => dec (frozen width old root depth i.val)

omit [Algebra Goldilocks E] in
theorem collapse_reads (γ : Fin d → E) (dec : Column width → Bits d → E) (ids : Fin t → Fin n)
    (accepted : b.authenticate width root depth (positions ids) xs aux = some trace)
    (seen : b.Seen final trace) (safe : Safe old final root depth) (i : Fin n) (hi : i ∈ picks ids) :
    values γ dec (unpack width (positions ids) xs i.val) =
      collapse γ (oracle dec old root depth) i := by
  have read := (b.flat_reads accepted seen safe).2 i.val ((mem_positions ids i).mpr hi)
  rw [values_eq,read,collapse_eq]
  rfl

theorem base_oracle (old : Cache) (root : Digest) (depth : ℕ) :
    oracle (n := n) (baseColumn (E := E) (d := d)) old root depth =
      embed E (fun i r => baseValue (frozen (2^d) old root depth i.val ((bitIndex d).symm r))) :=
  rfl

end Backend

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

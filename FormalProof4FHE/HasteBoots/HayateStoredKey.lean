module
public import FormalProof4FHE.HasteBoots.DecodedEvaluationKey
public import FormalProof4FHE.HasteBoots.HayateKeyLevels

@[expose] public section
/-!
# Public keys supplied as NTT tables

The auditor starts with the stored RGSW and switching polynomials.
Each of their words can be a lazy representative. After reduction
the NTT tables determine one coefficient key for all gates.
-/
namespace FormalProof4FHE.HasteBoots.HayateStoredKey

open NativeNTTRoots (goldilocksMain goldilocksMain_primitive)
open HayateTransform (Word Index ntt)
open HayateStatementWords (Key)
open HayateRadix (F)
open WhirMultiProof (Raw baseValue)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000

structure Tables (A : Type) where
  rotation : Fin 728 → Bool → Fin 8 → Bool → Index → A
  switching : Fin 13 → Bool → Index → A

def read (a : Tables Raw) : Tables F where
  rotation j c t b := baseValue ∘ a.rotation j c t b
  switching t b := baseValue ∘ a.switching t b

def store (pk : Key) : Tables F where
  rotation j c t b := ntt (pk.blind j c t b)
  switching t b := ntt (pk.switching t b)

def invert : Word → Word :=
  DecodedEvaluationKey.inverse 10 goldilocksMain goldilocksMain_primitive

theorem forward (a : Word) : ntt (invert a) = a :=
  DecodedEvaluationKey.transform_inverse 10 goldilocksMain goldilocksMain_primitive a

theorem backward (a : Word) : invert (ntt a) = a :=
  DecodedEvaluationKey.inverse_transform 10 goldilocksMain goldilocksMain_primitive a

def decode (a : Tables F) : Key where
  blind j c t b := invert (a.rotation j c t b)
  switching t b := invert (a.switching t b)

theorem store_decode (a : Tables F) : store (decode a) = a := by
  simp only [store,decode,forward]

theorem decode_store (pk : Key) : decode (store pk) = pk := by
  simp only [decode,store,backward]

theorem unique (a : Tables F) (pk : Key) : store pk = a ↔ pk = decode a := by
  constructor
  · rintro rfl
    exact (decode_store pk).symm
  rintro rfl
  exact store_decode _

theorem same_key (a b : Tables Raw) :
    decode (read a) = decode (read b) ↔
      (∀ j c t h i, (a.rotation j c t h i).val % HayateRadix.p =
        (b.rotation j c t h i).val % HayateRadix.p) ∧
      (∀ t h i, (a.switching t h i).val % HayateRadix.p =
        (b.switching t h i).val % HayateRadix.p) := by
  rw [← unique,store_decode]
  have iff (x y : Raw) : baseValue x = baseValue y ↔
      x.val % HayateRadix.p = y.val % HayateRadix.p := by
    rw [← HayateStatementWords.residue,← HayateStatementWords.residue]
    refine ⟨congrArg ZMod.val,fun h => ?_⟩
    simpa only [ZMod.natCast_zmod_val] using congrArg (fun n : ℕ => (n : F)) h
  simp only [read,Tables.mk.injEq,funext_iff,Function.comp_apply,iff]

end
end FormalProof4FHE.HasteBoots.HayateStoredKey

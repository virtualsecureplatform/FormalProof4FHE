module
public import FormalProof4FHE.HasteBoots.HayateSwitchStatement
public import FormalProof4FHE.HasteBoots.HayateGoldSix

@[expose] public section
/-! Canonical little-endian Goldilocks words and raw six-limb weights, in the same basis order as the projected opening. -/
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

open NativeFields HayateGoldSix

def gold (x : Goldilocks) : Raw := ⟨x.val, (ZMod.val_lt x).trans (by decide)⟩

theorem gold_eq (x : Goldilocks) : WhirMultiProof.baseValue (gold x) = x :=
  ZMod.natCast_zmod_val x

def sextic (x : K) : Sextic := fun j => gold (HayateGoldSix.basis.equivFun x j)

def value (x : Sextic) : K := HayateGoldSix.basis.equivFun.symm fun i => WhirMultiProof.baseValue (x i)

theorem value_sextic (x : K) : value (sextic x) = x := by
  unfold value sextic
  simp only [gold_eq,LinearEquiv.symm_apply_apply]

theorem vector_sextic (xs : List K) : (xs.map sextic).map value = xs := by
  simp [List.map_map,Function.comp_def,value_sextic]


theorem prepared_decodes (H : Hash) (m : Mode) (w : List K) :
    (prepare H m (w.map sextic)).values.map value = w := vector_sextic w

theorem bind_vectors (H : Hash) (s t : Digest) (m n : Mode) (w u : List K)
    (safe : ¬Clash H (trace H s m (w.map sextic) ++ trace H t n (u.map sextic)))
    (eq : H (absorb H s m (w.map sextic)) = H (absorb H t n (u.map sextic))) :
    s = t ∧ m = n ∧ w = u := by
  obtain ⟨a,b,c⟩ := binding H _ _ _ _ _ _ safe eq
  exact ⟨a,b,by rw [← vector_sextic w,c,vector_sextic]⟩

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

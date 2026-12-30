module
public import FormalProof4FHE.HasteBoots.HayateSwitchCreateRun
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupResult

@[expose] public section
/-! The files created by normal runs are exactly the encodings of the initial accepted field elements on the supplied stream. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Creation
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open HayateTape (Word)
open CanonicalByteMask (decode)
open Parameters (limb)
open Material (Data V bytes chunks file ok globals wordCall pieces)
open Parameters (Words assemble)
open InputIndexedOracle (World law)
variable (t : Supply) (x : Bytes) (w : World)

/-- Existential fuel represents finite normal execution with no fixed rejection limit. -/
def Emits := ∃ k u, create t k = some (ok .absent,⟨u,x,true⟩)

theorem fits : Parameters.total ≤ 2^64 := by
  rw [Parameters.total_eq]
  decide

attribute [local irreducible] Parameters.total Parameters.file array

theorem as_fn (ys : List Goldilocks) (h : ys.length = n) :
    ∃ v : Fin n → Goldilocks, ys = List.ofFn v := by
  subst n
  exact ⟨ys.get,(List.ofFn_get ys).symm⟩

theorem emits_iff : Emits t x ↔
    ∃ v : Words, (∃ f, List.ofFn v <+: accepted t f) ∧ x = array limb v := by
  constructor
  · rintro ⟨k,u,h⟩
    rw [create_eq] at h
    obtain ⟨_,f,len,out⟩ := sample_sound _ _ _ _ fits h
    have eq := congrArg IOState.written out
    change x = [] ++ (accepted t f).flatMap limb at eq
    rw [List.nil_append] at eq
    generalize hz : accepted t f = ys at len eq
    obtain ⟨v,rfl⟩ := as_fn ys len
    exact ⟨v,⟨f,by rw [hz]⟩,by rw [array]; exact eq⟩
  · rintro ⟨v,⟨f,h⟩,rfl⟩
    obtain ⟨k,u,ok⟩ := sample_complete .absent t _ f _ h (List.length_ofFn ..) fits
    rw [array]
    exact ⟨k,u,(create_eq t k).trans ok⟩

def Issued := Emits (Wire.Replay.Sampling.word [] w) x

theorem issued_iff :
    Issued x w ↔ ∃ v : Words, Wire.Replay.Sampling.outputs [] w v ∧ x = array limb v := by
  rw [Issued,emits_iff]
  simp only [Wire.Replay.Sampling.outputs,Wire.Replay.Sampling.decoded,
    Wire.Replay.Sampling.kept,accepted,first]

theorem issued_file (h : Issued x w) : x = Parameters.file (Parameters.generate w) := by
  obtain ⟨v,out,eq⟩ := (issued_iff x w).mp h
  rw [Parameters.file,Parameters.generate,Equiv.symm_apply_apply,Wire.Replay.Sampling.value _ out]
  exact eq

theorem issued_ae :
    ∀ᵐ y ∂law, ∀ buf, Issued buf y ↔ buf = Parameters.file (Parameters.generate y) := by
  filter_upwards [Parameters.finishes] with y done
  intro buf
  refine ⟨issued_file _ _,?_⟩
  rintro rfl
  rw [Parameters.file]
  exact (issued_iff _ _).mpr ⟨_,done,rfl⟩

theorem loads (h : Issued x w) (H : Bytes → Digest) (role : Bool) :
    Material.load H role x = some (some (Material.expected H (Parameters.generate w) role)) := by
  rw [issued_file _ _ h,Material.load_file]

end Creation

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

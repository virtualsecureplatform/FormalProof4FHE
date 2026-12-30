module
public import FormalProof4FHE.HasteBoots.HayateSwitchView

@[expose] public section
/-! At the last table the implementation checks the residual dot product,
point evaluations and each of six projected base-field encodings. Prove
equivalence for every query set, including draws with repetition. -/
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


namespace View

def atPoint (z : Fin p.m → K) (a : p.Message) :=
  dot (fun i => eqWeight z (bits i)) a

theorem atPoint_eq (enc : Encoder p) (z : Fin p.m → K) (a : p.Message) :
    atPoint (p := p) z a = point p.e z a := by
  rw [enc.index,← represent_eq,atPoint]
  apply congrArg (dot · a)
  funext j
  simpa only [Tensor.value,equalityTerm,one_mul,eqWeight,bits] using
    (sample_coeff z 1 j)

def endTest (enc : Encoder p) (v : View p) (y : p.Col → K) (ids : p.Draws)
    (a : p.Message) :=
  dot v.residual.finish a = v.value ∧
  (∀ j, atPoint (p := p) (v.pts j) a = collapse v.rows v.answers j) ∧
  ∀ d : Fin 6, ∀ j ∈ picks ids,
    projected enc.g enc.a j (fun k => HayateGoldSix.basis.equivFun (a k) d) =
      HayateGoldSix.basis.equivFun (y j) d

theorem Matches.end_iff {v : View p} {y : p.Col → K} {ids : p.Draws} {word : p.Columns}
    (h : v.Matches y ids word) (enc : Encoder p) (a : p.Message) :
    v.endTest enc y ids a ↔ (v.dense word).check a ids := by
  let B := HayateGoldSix.basis
  have lane (j : p.Col) (d : Fin 6) :
      B.equivFun (p.C j a) d = projected enc.g enc.a j (fun k => B.equivFun (a k) d) := by
    rw [enc.column]
    exact lifted_coord enc.g enc.a j ((LinearMap.proj d).comp B.equivFun.toLinearMap) a
  simp only [endTest,dense,afterFold,State.check,satisfies_iff,atPoint_eq enc]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro check i hi
    apply B.equivFun.injective
    funext d
    rw [lane,← h i hi]
    exact check d i hi
  · intro check d i hi
    rw [← lane,h i hi,check i hi]

end View

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

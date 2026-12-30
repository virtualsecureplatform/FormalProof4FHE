module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupLoop

@[expose] public section
/-! The two hash update loops encode the geometry, domain root and every chunk in order. -/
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

namespace Material
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open WhirMultiProof (Raw raw baseValue array)
open NativeIndexInputView (readU64)
open NativeTranscript (utf8)
open Parameters (limb)
variable (H : Bytes → Digest)
variable (a : Setup) (i : Fin 6) (buf : Bytes) (ss : List StageData) (gs : List Geometry)
  (xs : SourceWords)


theorem header_path (ns : List ℕ) :
    Code.Path (buildVM H) Code.buildSetup (headers a i buf ss gs xs ns) (5*ns.length+10)
      (packingWeights a i (buf ++ ns.flatMap (littleEndian 8) ++ limb (liveRoots i))
        ss gs xs (Blocks.chunks 2047 (stageWords a i))) := by
  induction ns generalizing buf with
  | nil =>
    rw [List.flatMap_nil,List.append_nil]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | cons n ns ih =>
    rw [List.flatMap_cons,← List.append_assoc,List.length_cons,
      show 5*(ns.length+1)+10 = 5+(5*ns.length+10) by omega]
    refine Code.Path.trans ?_ (ih (buf ++ littleEndian 8 n))
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem chunk_step (ys : List (List Goldilocks)) (us : List Goldilocks) :
    Code.Path (buildVM H) Code.buildSetup
      (packingWeights a i buf ss gs xs (us::ys)) 9
      (packingWeights a i (buf ++ us.flatMap limb) ss gs xs ys) := by
  intro b
  let e := packingWeights a i buf ss gs xs (us::ys)
  let m := e.before (buildVM H) Code.buildSetup b 4
  have step : (buildVM H).run Code.buildSetup (e.start b) 5 =
      Code.resume 76 62 (show Step from do
        let out ← pack [] us
        pure (.absent,m.write 72 (bytes out))) := rfl
  rw [show 9 = 5+4 by rfl,Machine.run_add,step,pack_eq,List.nil_append]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩


theorem chunk_path (ys : List (List Goldilocks)) :
    Code.Path (buildVM H) Code.buildSetup
      (packingWeights a i buf ss gs xs ys) (9*ys.length+4)
      (outer (buf ++ ys.flatten.flatMap limb) (ss ++ [stageAt a i]) gs xs) := by
  induction ys generalizing buf with
  | nil =>
    rw [List.flatten_nil,List.flatMap_nil,List.append_nil]
    intro b
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  | cons us ys ih =>
    rw [List.flatten_cons,List.flatMap_append,← List.append_assoc,List.length_cons,
      show 9*(ys.length+1)+4 = 9+(9*ys.length+4) by omega]
    exact (chunk_step H a i buf ss gs xs ys us).trans (ih _)

def stageCost := 49 + 9*(Blocks.chunks 2047 (stageWords a i)).length

theorem stage_path :
    Code.Path (buildVM H) Code.buildSetup
      (outer buf ss (geometryAt i::gs) ((stageWords a i).map limb ++ xs)) (stageCost a i)
      (outer (buf ++ Parameters.record a i) (ss ++ [stageAt a i]) gs xs) := by
  have h := (next_stage H a i buf ss gs xs).trans
    (header_path H a i buf ss gs xs (headerWords i))
  have t := h.trans (chunk_path H a i _ ss gs xs _)
  rw [Blocks.flatten] at t
  have len : (headerWords i).length = 6 := rfl
  rw [len,show 5+(5*6+10)+(9*(Blocks.chunks 2047 (stageWords a i)).length+4) =
    stageCost a i by unfold stageCost; omega] at t
  simp only [headerWords,Parameters.record,Parameters.body,Parameters.header,array,
    stageWords,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at t ⊢
  exact t

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

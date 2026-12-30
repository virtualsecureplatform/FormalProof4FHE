module
public import FormalProof4FHE.HasteBoots.HayateSwitchSetupServices

@[expose] public section
/-! Trace the setup constructor from its domain separator to each plan and array of six counts. -/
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

def separator := utf8 "hayate/prs/setup/v1"

def outer : Entry := ⟨13,[(2,sourcePtr),(5,hashState buf),(11,stages ss),(14,sched gs)],xs⟩

def headerWords : List ℕ :=
  [(stage i).K,2^depth i,(stage i).rate,(stage i).w,(stage i).samples,(stage i).draws]

def working : Live Data :=
  [(2,sourcePtr),(5,hashState buf),(11,stages ss),(14,sched gs),
    (20,.word (2^depth i)),(23,.word (stage i).samples),(24,.word (stage i).draws),
    (25,view (planAt a i))]

def headers (ns : List ℕ) : Entry :=
  ⟨26,(39,counts ns)::working a i buf ss gs,xs⟩

def packingWeights (ys : List (List Goldilocks)) : Entry :=
  ⟨54,(66,batches ys)::working a i buf ss gs,xs⟩

def args (role : Bool) : List V := [.flag role,sourcePtr]

theorem begin_build (role : Bool) :
    (outer separator [] ((indices role).map geometryAt) xs).has
      (Code.invoke (buildVM H) Code.buildSetup 6 (args role) xs) := by
  cases role <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem next_stage :
    Code.Path (buildVM H) Code.buildSetup
      (outer buf ss (geometryAt i::gs) ((stageWords a i).map limb ++ xs)) 5
      (headers a i buf ss gs xs (headerWords i)) := by
  intro b
  let e := outer buf ss (geometryAt i::gs) ((stageWords a i).map limb ++ xs)
  let m := e.before (buildVM H) Code.buildSetup b 2
  have step : (buildVM H).run Code.buildSetup (e.start b) 3 =
      Code.resume 25 20 (show Step from do
        let (p,s) ← plan (stage i).K (stage i).rate (stage i).w
          ((stageWords a i).map limb ++ xs)
        pure (view p,{m with state := s})) := rfl
  rw [show 5 = 3+2 by rfl,Machine.run_add,step,plan_eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

end Material

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

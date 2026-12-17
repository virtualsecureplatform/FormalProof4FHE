module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteLimit
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteBinding

@[expose] public section
/-! Build a concrete submission from the honest nonce search, trace and four attached roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompletePacket
open InputIndexedOracle NativeTranscript
open WhirHonestDecoderPublic (Plan TripleFor entry parse)
open WhirHonestDecoderClaim (claim)
open WhirHonestCompleteBinding (Space Envelope attachHeader compiled publicRows read)
open WhirHonestCompleteResponse (config rows budget response)
open WhirHonestHeader (Header finish)
open WhirHonestParent (seed)
open WhirHonestCompleteMine (mine Produced Ready)
open WhirHonestParentRegistry (data)
open WhirHonestParentReplay (respond)
open WhirHonestParentPrice (bound)
open WhirHonestStreamProfile (profile)
open WhirHonestLayout (Layout)
open WhirHonestAdaptivePlan (cost value)
open WhirHonestProver (generate)
open WhirGroundQueries (answer)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirForkVerifier (Wire Output)
noncomputable section

variable (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
  (h : Header) (l : Layout) (a b d : Memory) (v : ℕ → K) (w : World)

abbrev aux := config p.base (rows p.base)

abbrev parent := finish (aux p) l w (compiled p t s) (attachHeader p t e h) a b d

def proof : Option (Wire p.base.k) := do
  let c := compiled p t s
  let ns ← answer (mine (aux p) l c (attachHeader p t e h) a b d v) w
  let out ← generate (aux p) w c (parent p t s e h l a b d w) a b d (seed (aux p) l w c a b d) v ns
  pure out.1

def produced := Produced (aux p) l (compiled p t s) (attachHeader p t e h) a b d v w

def ready := Ready (aux p) l (compiled p t s) (attachHeader p t e h) a b d w

abbrev selected := entry p t s.room s.free (parent p t s e h l a b d w)

theorem decoded :
    WhirHonestParentSubmission.read (profile p.base) (parse p) (parent p t s e h l a b d w) =
      some (selected p t s e h l a b d w) :=
  read p t s e h _ rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem verified (ok : produced p t s e h l a b d v w) :
    let _ := (profile p.base).nz
    let r := parent p t s e h l a b d w
    let pub := data (selected p t s e h l a b d w)
    ∃ f o, proof p t s e h l a b d v w = some f ∧
      value (respond p.base.pow18 p.base.d pub bound p.base.fuel r f) w = some (r,f,o) ∧
      cost (respond p.base.pow18 p.base.d pub bound p.base.fuel r f) w ≤
        budget p.base.fuel p.base.k := by
  let _ := (profile p.base).nz
  obtain ⟨ns,found,_,done⟩ := ok
  let c := compiled p t s
  let r := parent p t s e h l a b d w
  obtain ⟨f,o,tr,gen,yes,le⟩ := response c r a b d w (rows p.base)
    (seed (aux p) l w c a b d) v ns done _ (publicRows p t s r)
  refine ⟨f,o,?_,yes,le⟩
  unfold proof
  dsimp only
  rw [found]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact Option.bind_eq_some_iff.mpr ⟨(f,o,tr),gen,rfl⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompletePacket

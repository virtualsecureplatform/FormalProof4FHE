module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteChecked
public import FormalProof4FHE.HasteBoots.WhirHonestArithmetic

@[expose] public section
/-! Derive readiness from arithmetic messages for a true PBS computation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteInputs
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestDecoderClaim (claim)
open WhirPbsRows (Ciphertext)
open WhirPbsRelation (result)
open WhirHonestLayout (standalone)
open WhirHonestCompleteBinding (Space Envelope attachHeader)
open WhirHonestCompletePacket (aux ready)
open WhirHonestStageInputs (Prover)
open WhirHonestBranches (br ks parent)
open WhirFixedAssignment (Fixed assignment compiled)
open WhirHonestHeader (Header)
open WhirOtp (Memory)
open WhirPbsHonest (Wiring honest)
noncomputable section

variable (p : Plan) (x y : Ciphertext p.params.header.setup.config.lwe.val)
  (a : Memory) (wiring : Digest → Wiring p.base.m p.params.header.setup.config.n.val)

def triple : TripleFor p := (x,y,result (claim p.params (x,y,x)))

abbrev statement := claim p.params (triple p x y)

theorem correct : (statement p x y).output = result (statement p x y) := rfl

def design : Plan := {p with layout := fun r => honest (statement p x y) a (wiring r)}

variable (s : Space (design p x y a wiring) (triple p x y))

def fixed : Fixed := ⟨p.base,statement p x y,a,wiring,s.room,s.free⟩

variable (u : Fixed) (b : Prover (compiled u).br (compiled u).rl)
  (d : Prover (compiled u).ks (compiled u).rr) (h : Header) (w : World)

abbrev config := WhirHonestCompleteResponse.config u.base (WhirHonestCompleteResponse.rows u.base)

abbrev root := parent (config u) standalone w h u b d

structure Inputs : Prop where
  template : WhirHonestBaseCircuit.Template (assignment u) (root u b d h w)
  messages : WhirHonestArithmetic.Messages u b d (root u b d h w)

theorem prepared (right : u.claim.output = result u.claim) (ok : Inputs u b d h w) :
    WhirHonestCompleteMine.Ready (config u) standalone (compiled u) h u.aux (br u b) (ks u d) w := by
  have z := WhirHonestArithmetic.verified u b d (config u) standalone w h
    ⟨ok.template,right,ok.messages⟩
  have y := WhirHonestBranches.verified _ _ _ _ _ _ _ z
  have x := WhirHonestHistograms.verified _ _ _ _ _ _ _ y
  have f := WhirHonestRegistered.verified _ _ _ _ _ _ _ x
  obtain ⟨mem,base⟩ := f.base
  exact ⟨(WhirPbsTransfer.compiled (assignment u) _ f.sep base).mpr right,f.lookup,
    WhirHonestParent.separate _ _ _ _ _ _⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteInputs

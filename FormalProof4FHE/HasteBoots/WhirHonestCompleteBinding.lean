module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCap
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderRows

@[expose] public section
/-! Construct the honest Protocol 13 binding before attaching the four computed roots. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteBinding
open InputIndexedOracle NativeTranscript
open WhirHonestDecoderPublic (Plan TripleFor parse bound original admission entry)
open WhirHonestDecoderWire (Sources frame front sizes)
open WhirHonestDecoderClaim (claim encode)
open WhirHonestHeader (Header)
open WhirHonestParentRegistry (data)
open WhirHonestParentReplay (agrees)
open WhirHonestStreamProfile (profile)
open WhirHonestCompleteResponse (rows)
open WhirAuxFork (Parent)
open WhirPbsCase (build)
noncomputable section

variable (p : Plan) (t : TripleFor p)

def body (src : Sources) := (encode p.params.header.setup.config.lwe.isLt t,src)

def frames (src : Sources) := front p.params.header ++ [frame p.params.header (body p t src)]

structure Envelope where
  src : Sources
  count : sizes p.params.header (body p t src)
  fits : ∀ f ∈ frames p t src, TranscriptFrame.Valid f

def attachHeader (e : Envelope p t) (h : Header) : Header :=
  {h with prior := frames p t e.src ++ h.prior
          valid := fun f hf => (List.mem_append.mp hf).elim (e.fits f) (h.valid f)}

theorem binds (e : Envelope p t) (h : Header) (a : Parent)
    (eq : a.prior = (attachHeader p t e h).prior) : bound p a t := by
  refine ⟨e.src,h.prior,e.count,?_⟩
  rw [eq]
  simp only [attachHeader,frames,List.append_assoc,List.singleton_append,body]

structure Space : Prop where
  room : ∀ d, WhirPbsPlacement.Fits (p.base.reg.template d) (claim p.params t) (p.layout d)
  free : ∀ d, WhirPbsPlacement.Available (p.base.reg.template d).job
    (WhirPbsCompiler.compile (claim p.params t) (p.layout d))

variable (s : Space p t)

abbrev request := original p t s.room s.free
abbrev compiled := build (request p t s)

theorem publicRows (a : Parent) :
    agrees (data (entry p t s.room s.free a)) (rows (compiled p t s)) a :=
  WhirHonestDecoderRows.same (request p t s) a

theorem read (e : Envelope p t) (h : Header) (a : Parent)
    (eq : a.prior = (attachHeader p t e h).prior) :
    WhirHonestParentSubmission.read (profile p.base) (parse p) a =
      some (entry p t s.room s.free a) :=
  admission p t s.room s.free a (binds p t e h a eq)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteBinding

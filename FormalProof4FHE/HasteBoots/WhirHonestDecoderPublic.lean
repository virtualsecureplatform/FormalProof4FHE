module
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderCase
public import FormalProof4FHE.HasteBoots.WhirHonestDecoderPrefix

@[expose] public section
/-! Decode the public PBS request from the exact parent input under fixed verifier parameters. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestDecoderPublic
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open WhirAuxFork (Parent key)
open WhirPbsCase (Request build)
open WhirRootRegistration (root)
open WhirHonestDecoderCase (install specialize)
open WhirHonestDecoderClaim (Parameters Triple claim encode)
open WhirHonestDecoderWire (front frame sizes Sources extract)
open WhirHonestStreamProfile (profile)
open WhirHonestParentRegistry (Entry)
noncomputable section

structure Plan where
  params : Parameters
  base : WhirLogSelection.Case
  descriptor : WhirHonestDecoderPrefix.Descriptor
  preamble : params.header.preamble = WhirHonestDecoderPrefix.preamble base.d descriptor
  layout : Digest → WhirPbsCompiler.Layout base.m params.header.setup.config.n.val

variable (p : Plan)

abbrev TripleFor := Triple p.params.header.setup.config.lwe.val

def parse (bytes : Input) : Option Request := do
  let a ← WhirHonestDecoderParent.parse p.base.d bytes
  let msg ← extract p.params.header a.prior
  let t ← WhirHonestDecoderClaim.read p.params.header.setup.config.lwe.isLt msg.1
  install p.base a (claim p.params t) (p.layout (root a))

def bound (a : Parent) (t : TripleFor p) :=
  let h := p.params.header
  ∃ src : Sources, ∃ tail, sizes h (encode h.setup.config.lwe.isLt t,src) ∧
    a.prior = front h ++ frame h (encode h.setup.config.lwe.isLt t,src) :: tail

theorem digest (a : Parent) (t : TripleFor p) (ok : bound p a t) :
    a.prior[2]? = some ⟨0,utf8 "trusted profile",List.ofFn p.base.d⟩ := by
  obtain ⟨src,tail,_,eq⟩ := ok
  rw [eq,front,p.preamble,List.append_assoc]
  exact WhirHonestDecoderPrefix.digest _ _ _

theorem origin (bytes : Input) (y : Request) (hit : parse p bytes = some y) :
    ∃ a t, key p.base.d a = bytes ∧ bound p a t ∧ y.claim = claim p.params t ∧
      profile (build y) = profile p.base := by
  obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨s,src⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,v,rfl⟩ := WhirHonestDecoderCase.source _ _ _ _ _ h
  have eq : encode p.params.header.setup.config.lwe.isLt t = s :=
    (WhirHonestDecoderClaim.exact _ _ _).mp ht
  subst s
  obtain ⟨ok,tail,eq⟩ := WhirHonestDecoderWire.origin _ _ _ hs
  exact ⟨a,t,(WhirHonestDecoderParent.exact _ _ _).mp ha,⟨src,tail,ok,eq⟩,rfl,WhirHonestDecoderCase.shape _ _ _ _ u v⟩

variable (t : TripleFor p)
  (room : ∀ d, WhirPbsPlacement.Fits (p.base.reg.template d) (claim p.params t) (p.layout d))
  (free : ∀ d, WhirPbsPlacement.Available (p.base.reg.template d).job
    (WhirPbsCompiler.compile (claim p.params t) (p.layout d)))

def original : Request := ⟨p.base,claim p.params t,p.layout,room,free⟩

variable (a : Parent)

theorem roundtrip (ok : bound p a t) :
    parse p (key p.base.d a) = some (specialize (original p t room free) a) := by
  obtain ⟨src,tail,len,eq⟩ := ok
  simp only [parse,WhirHonestDecoderParent.roundtrip,Option.bind_eq_bind,Option.bind_some,eq,
    WhirHonestDecoderWire.recover _ _ _ len,WhirHonestDecoderClaim.roundtrip]
  exact WhirHonestDecoderCase.installed _ _ _ _ (room _) (free _)

def entry : Entry (profile p.base) := ⟨specialize (original p t room free) a,
  WhirHonestDecoderCase.shape p.base a _ _ (room _) (free _)⟩

theorem admission (ok : bound p a t) :
    WhirHonestParentSubmission.read (profile p.base) (parse p) a =
      some (entry p t room free a) := by
  unfold WhirHonestParentSubmission.read
  rw [show (profile p.base).d = p.base.d from rfl,roundtrip p t room free a ok]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact dite_eq_left (entry p t room free a).shape

end
end FormalProof4FHE.HasteBoots.WhirHonestDecoderPublic

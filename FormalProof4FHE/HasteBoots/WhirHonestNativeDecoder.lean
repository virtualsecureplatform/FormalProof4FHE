module
public import FormalProof4FHE.HasteBoots.WhirHonestNativeFrames

@[expose] public section
/-! Decode a sampled registry from the parent suffix. The PBS statement
always comes from the ordinary public ciphertext frame. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestNativeDecoder
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirFixedAssignment (Fixed assignment)
open WhirPbsAssignment (request)
open WhirPbsRelation (Claim)
open WhirAuxFork (Parent key)
open WhirHonestDecoderPublic (Plan TripleFor bound)
open WhirHonestDecoderWire (front extract frame)
open WhirHonestDecoderClaim (claim encode read)
open WhirHonestDecoderCase (install specialize)
open WhirHonestCompleteBinding (Envelope frames)
open WhirHonestNativeFrames (gap)
open WhirHonestStreamProfile (profile)
noncomputable section

def build (z : Parent) (c : Claim) (u : Fixed) :=
  if h : u.claim.n = c.n then
    install u.base z c (WhirPbsHonest.honest c u.aux
      (h ▸ u.wiring (WhirRootRegistration.root z) : WhirPbsHonest.Wiring u.base.m c.n))
  else none

theorem built (z : Parent) (u : Fixed) :
    build z u.claim u = some (specialize (request (assignment u)) z) := by
  unfold build
  rw [dite_eq_left rfl]
  exact WhirHonestDecoderCase.installed _ _ _ _ (u.room _) (u.free _)

theorem statement (z : Parent) (c : Claim) (u : Fixed) (y : WhirPbsCase.Request)
    (hit : build z c u = some y) : y.claim = c := by
  unfold build at hit
  split at hit
  · obtain ⟨_,_,rfl⟩ := WhirHonestDecoderCase.source _ _ _ _ _ hit
    rfl
  · contradiction

variable (p : Plan) (restore : Input → Option Fixed)
local notation "H" => p.params.header

def suffix (z : Parent) := z.prior.drop ((front H).length + 1)

def parse (bs : Input) : Option WhirPbsCase.Request := do
  let z ← WhirHonestDecoderParent.parse p.base.d bs
  let msg ← extract H z.prior
  let t ← read (H).setup.config.lwe.isLt msg.1
  let data ← WhirHonestNativeFrames.parse (suffix p z)
  let u ← restore data
  build z (claim p.params t) u

theorem origin (bs : Input) (y : WhirPbsCase.Request) (hit : parse p restore bs = some y) :
    ∃ z t, key p.base.d z = bs ∧ bound p z t ∧ y.claim = claim p.params t := by
  obtain ⟨z,hz,h⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨s,src⟩,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u,_,found⟩ := Option.bind_eq_some_iff.mp h
  have eq : encode (H).setup.config.lwe.isLt t = s :=
    (WhirHonestDecoderClaim.exact _ _ _).mp ht
  subst s
  obtain ⟨ok,tail,e⟩ := WhirHonestDecoderWire.origin _ _ _ hs
  exact ⟨z,t,(WhirHonestDecoderParent.exact _ _ _).mp hz,
    ⟨src,tail,ok,e⟩,statement _ _ _ _ found⟩

theorem roundtrip (t : TripleFor p) (e : Envelope p t) (z : Parent) (bs : Input) (u : Fixed)
    (prior : z.prior = frames p t e.src ++ (gap bs).frames)
    (back : restore bs = some u) (eq : claim p.params t = u.claim) :
    parse p restore (key p.base.d z) = some (specialize (request (assignment u)) z) := by
  have tail : suffix p z = (gap bs).frames := by
    unfold suffix
    rw [prior]
    have len : (frames p t e.src).length = (front H).length + 1 := by simp [frames]
    rw [← len,List.drop_left]
  have msg : extract H z.prior = some (encode (H).setup.config.lwe.isLt t,e.src) := by
    rw [prior,frames,List.append_assoc,List.singleton_append]
    exact WhirHonestDecoderWire.recover _ _ _ e.count
  simp only [parse,WhirHonestDecoderParent.roundtrip,Option.bind_eq_bind,Option.bind_some,
    tail,msg,WhirHonestDecoderClaim.roundtrip,WhirHonestNativeFrames.read,back,eq,built]

theorem sound {X : Type} (q : OracleProgram.Program X)
    (route : X → WhirHonestStreamDesign.Request) (size : p.base.n ≤ 2^94) :
    law (WhirHonestParentChecked.forged (profile p.base) (parse p restore) p.base.fuel q route) ≤
      1 / 2^80 :=
  WhirHonestParentChecked.sound _ _ _ q route size

end
end FormalProof4FHE.HasteBoots.WhirHonestNativeDecoder

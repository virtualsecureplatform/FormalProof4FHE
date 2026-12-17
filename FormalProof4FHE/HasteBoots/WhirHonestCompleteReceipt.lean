module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteStart
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteJoint

@[expose] public section
/-! Combine a fixed sampling experiment with a submission carrying the generated wire. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteReceipt
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestDecoderClaim (claim)
open WhirHonestCompleteBinding (Space Envelope compiled)
open WhirHonestCompletePacket (parent proof ready)
open WhirHonestCompleteChecked (Prefix passes submit)
open WhirHonestCompleteCollect (sampled picked price)
open WhirHonestCompleteStart (Receipts start)
open WhirHonestCompleteJoint (Range joint)
open WhirHonestStreamDesign (Request)
open WhirHonestStreamEightyGame (rows)
open WhirHonestStreamProfile (profile)
open WhirHonestRecipeSelection (FirstOnly)
open WhirHonestCompiled (spec)
open WhirHonestHeader (Header)
open WhirHonestLayout (Layout)
open WhirOtp (Memory)
open WhirGoldFour (K)
open WhirForkVerifier (Wire)
open WhirAuxFork (Parent)
noncomputable section

variable (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
  (h : Header) (l : Layout) (a b d : Memory) (v : ℕ → K)
  (send : World → Wire p.base.k → Request)

abbrev caseAt (u : Request) (ok : u.table.ready = true) (w : World) :=
  WhirFixedAssignment.compiled (picked u ok w)

structure Delivery (u : Request) (w : World) (z : Parent) (f : Wire p.base.k) : Prop where
  claimEq : claim p.params t = u.table.design.claim
  small : rows u.table
  first : FirstOnly u.layout
  mode : u.install = false
  ok : u.table.ready = true
  hit : sampled u ok w
  same : profile (caseAt u ok w) = profile p.base
  fuel : (caseAt u ok w).fuel = p.base.fuel
  mult : (spec (compiled p t s) z).claims = (spec (caseAt u ok w) z).claims
  logs : ∃ g : Wire (caseAt u ok w).k, HEq g f ∧ Receipts w z (caseAt u ok w) g (price u ok)

private theorem mult {k n : ℕ} (f : Wire k) (g : Wire n) (castWire : HEq g f)
    (dim : n = k) : g.mult = f.mult := by
  subst n
  cases eq_of_heq castWire
  rfl

theorem prepared (w : World) (f : Wire p.base.k) (gen : proof p t s e h l a b d v w = some f)
    (ok : Delivery p t s (send w f) w (parent p t s e h l a b d w) f) :
    Prefix p t s e h l a b d send w f := by
  obtain ⟨g,eq,logs⟩ := ok.logs
  have same := (mult f g eq (congrArg WhirHonestStreamProfile.Profile.k ok.same)).trans
    ((WhirHonestCompleteBody.claims p t s e h l a b d v w f gen).trans ok.mult)
  have result := start _ _ _ _ _ f ok.ok ok.first ok.mode ok.small ok.hit _ rfl ok.same ok.fuel
    g eq same logs
  exact ⟨ok.claimEq,result.1,result.2⟩

theorem completeness (r : Request) (ok : r.table.ready = true) (range : Range p r ok l)
    (valid : ∀ w, sampled r ok w → ready p t s e h l a b d w)
    (issued : ∀ w, sampled r ok w → ∀ f, proof p t s e h l a b d v w = some f →
      Delivery p t s (send w f) w (parent p t s e h l a b d w) f) :
    law {w | ¬ passes p t s e h l a b d v send w} ≤ 1 / 2^128 := by
  refine joint p r ok l t s e h a b d v range _ valid ?_
  intro w hit made
  exact submit p t s e h l a b d v send w made
    (fun f gen => prepared p t s e h l a b d v send w f gen (issued w hit f gen))

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteReceipt

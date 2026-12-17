module
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteIssue
public import FormalProof4FHE.HasteBoots.WhirHonestCompleteCoverage

@[expose] public section
/-! Quantitative completeness of the capped checked verifier with a fixed public decoder. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestCompleteFinal
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirHonestDecoderPublic (Plan TripleFor)
open WhirHonestDecoderClaim (claim)
open WhirHonestCompleteBinding (Space Envelope compiled)
open WhirHonestCompletePacket (parent proof ready)
open WhirHonestCompleteChecked (Prefix passes submit)
open WhirHonestCompleteCollect (sampled picked price)
open WhirHonestCompleteStart (Receipts start)
open WhirHonestCompleteJoint (Range)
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
open WhirHonestCompleteBundle (clear joint)
open WhirHonestCompleteCoverage (producer covered collect branch seed)
open WhirHonestCompleteReceipt (Delivery caseAt prepared)
open WhirHonestCompleteIssue (Static Written issued)
open WhirHonestCompleteDirect (bits)
open WhirHonestMining (Good)
open WhirHonestCompleteClear (Safe)
open WhirHonestStreamProfile (Profile)
open OracleProgram (Program)
open WhirSharedMachine (history)
noncomputable section

variable (p : Plan) (t : TripleFor p) (s : Space p t) (e : Envelope p t)
  (h : Header) (l : Layout) (a b d : Memory) (v : ℕ → K)
  (send : World → Wire p.base.k → Request)

variable {A B : Type} (left : Program A) (right : Program B)
    (r : Request) (ok : r.table.ready = true)

abbrev logOf {C : Type} (prog : Program C) (w : World) :=
  (history OracleProgramMachine.step (2^46) prog w).2

structure Honest (u : Request) (w : World) (z : Parent) (f : Wire p.base.k) : Prop where
  claimEq : claim p.params t = u.table.design.claim
  small : rows u.table
  mode : u.install = false
  readyTable : u.table.ready = true
  config : Static u readyTable
  reuse : producer u readyTable w = producer r ok w
  stage : covered u readyTable w (logOf left w)
  same : profile (caseAt u readyTable w) = profile p.base
  fuel : (caseAt u readyTable w).fuel = p.base.fuel
  mult : (spec (compiled p t s) z).claims = (spec (caseAt u readyTable w) z).claims
  written : sampled u readyTable w → ∃ g : Wire (caseAt u readyTable w).k,
    HEq g f ∧ Written u readyTable w z g (logOf left w) (logOf right w)

private theorem sampling {S R : Type} {q e : ℕ} (aux : WhirOodBinding.Auxiliary S R q e)
    (layout : Layout) (v : WhirFixedAssignment.Fixed) (w : World)
    (j : WhirHonestQuerySchedule.Job v) (obs : List Observation) :
    let c := WhirHonestCompleteIssue.current w aux layout v j
    0 < c.fuel → Safe c.d c.fuel w obs → 0 < v.base.fuel ∧ Safe v.base.d v.base.fuel w obs :=
  fun h s => ⟨h,s⟩

set_option maxHeartbeats 650000 in
theorem deliver (u : Request) (w : World) (z : Parent) (f : Wire p.base.k)
    (data : Honest p t s left right r ok u w z f)
    (first : FirstOnly r.layout) (pos : 0 < p.base.fuel) (hit : sampled r ok w)
    (x : clear p left w) (y : clear p right w) (good : Good (bits p) 267 w) :
    Delivery p t s u w z f := by
  let c := caseAt u data.readyTable w
  have dEq : c.d = p.base.d := congrArg Profile.d data.same
  have gEq : c.pow18 = p.base.pow18 := congrArg Profile.pow18 data.same
  have fEq : c.fuel = p.base.fuel := data.fuel
  have safe (m : List Observation) (h : Safe p.base.d p.base.fuel w m) :
      Safe c.d c.fuel w m := by rw [dEq,fEq]; exact h
  have diff : Good (if c.pow18 then 18 else 17) 267 w := by rw [gEq]; exact good
  have positive : 0 < c.fuel := fEq.symm ▸ pos
  have done := branch r ok w first hit
  rw [← data.reuse] at done
  have h := sampling u.advice.aux u.layout (seed u data.readyTable) w
    (WhirHonestCompleteCollect.chosen u data.readyTable w) (logOf left w) positive (safe _ x)
  have sampledNow := collect u data.readyTable w data.config.first h.1 done _ h.2 data.stage
  obtain ⟨g,eq,full⟩ := data.written sampledNow
  exact ⟨data.claimEq,data.small,data.config.first,data.mode,data.readyTable,sampledNow,
    data.same,data.fuel,data.mult,g,eq,issued _ _ _ _ _ _ _ data.config sampledNow full
      positive (safe _ x) (safe _ y) diff⟩

theorem completeness (range : Range p r ok l)
    (valid : ∀ w, sampled r ok w → ready p t s e h l a b d w)
    (honest : ∀ w, sampled r ok w → ∀ f, proof p t s e h l a b d v w = some f →
      Honest p t s left right r ok (send w f) w (parent p t s e h l a b d w) f) :
    law {w | ¬ passes p t s e h l a b d v send w} ≤ 1 / 2^128 := by
  refine joint p r ok l left right t s e h a b d v range _ valid ?_
  intro w x y hit made good
  refine submit p t s e h l a b d v send w made ?_
  intro f gen
  exact prepared p t s e h l a b d v send w f gen
    (deliver p t s left right r ok _ _ _ _ (honest w hit f gen) range.first
      (lt_of_lt_of_le (by decide : 0 < 9) range.fuel) hit x y good)

end
end FormalProof4FHE.HasteBoots.WhirHonestCompleteFinal

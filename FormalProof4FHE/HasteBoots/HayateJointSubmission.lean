module
public import FormalProof4FHE.HasteBoots.HayateJointVecCheck
public import FormalProof4FHE.HasteBoots.HayateJointRealBound

@[expose] public section
/-! Link arbitrary serialized projected openings to the
registered experiment. Directory resolution and the exact seed are
obtained from vector verification and the earlier child transcript. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open NativeRootMessage (Digest)
open Wire (Bytes)
open Wire.Replay
open PublicCoin (Response)
open InputIndexedOracle (World Byte law shake)
open HayateAverage (mean)
open HayateWave (mass cut)
open MeasureTheory
open Circuit.Replay
open HayateWide.Reversible (run probability)
set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace ByteOracle.Xof
variable {L n q k dense : ℕ} {m : Rotation k} {s : Key k}
    {R : Type} [Fintype R] [DecidableEq R]

open Circuit.Replay (PacketAt)
open WhirTableSlots (Tables)
open HayateConsistency (Log agrees)
open HayatePayload (Stream)
variable {a : Setup} {i : Fin 6} {goal : Circuit.Statement k → Prop} {role : Spec i k goal}



namespace Submitted

variable {main : Bool} {task : Spec (Vectors.index main) k goal}

def hits (L : ℕ) (keys : List (Hash L)) (xs : List Bytes) :=
  ∀ x ∈ xs, ∃ k ∈ keys, enc L k = x

def run (main : Bool) {task : Spec (Vectors.index main) k goal}
    (scanner : task.Scanner a (Outer L))
    (ns : Output L R → Fin task.schedule.length → Outer L) (w : World) (z : Output L R)
    (dense : ℕ) (names : Names) (keys : List (Hash L)) (c : Circuit.Statement k)
    (page : Stream) (bs : Bytes) :=
  ∃ (p : task.Paper) (e : Cursor) (t cap : ℕ) (fit : cap < 2^64)
    (width : Fin 1024) (d : Vectors.Pending t width) (pf : Vectors.Proof),
    Vectors.encoded (backend (Single.Xof.hash w)) (Single.Xof.feed w)
      (Parameters.tail a) a main cap fit d bs = .done e ∧
    Vectors.codec.read bs = some (pf,[]) ∧ Vectors.registered d pf dense ∧
    ∃ h : Vectors.Dimensions d pf cap, ∃ eq : Vectors.target h (Vectors.index main) = p.target,
    let u := Vectors.tables d pf
    let lab := PublicRows.assign (d.total.trans (congrArg Sigma.fst eq)) (task.pub c)
    names = e.names ∧ hits L keys e.queries ∧
    hits L keys (Directory.queries u h.valid fit (Single.Xof.hash w)) ∧
    PublicRows.trusted a (Vectors.index main) u h.valid (Single.Xof.hash w)
      (enc L) (receipt w keys) lab ∧
    p.checked a (List.ofFn (response L w ∘ ns z)) c page ∧
    scanner.observed ns (response L w) z (enc L) (receipt w keys) u p

omit [Fintype R] [DecidableEq R] in
theorem accepted_bytes {scanner : task.Scanner a (Outer L)}
    {ns : Output L R → Fin task.schedule.length → Outer L} {w : World} {z : Output L R}
    {names : Names} {keys : List (Hash L)} {c : Circuit.Statement k} {page : Stream} {bs : Bytes}
    (pass : run main scanner ns w z dense names keys c page bs) :
    accepted scanner ns w z dense names keys c page := by
  obtain ⟨p,e,t,cap,fit,width,d,pf,verify,read,ann,h,eq,names,domain,dir,keys,checks,order⟩ := pass
  obtain ⟨u,dec,ok⟩ := Vectors.encoded_iff.mp verify
  obtain rfl := Prod.mk.inj (Option.some.inj (dec.symm.trans read)) |>.1
  obtain ⟨_,resolved,success⟩ := Vectors.check_iff.mp ok
  obtain ⟨packet,sent,target,done⟩ := Vectors.issue h ann success
  exact ⟨packet,p,e,t,cap,_,⟨sent,target.trans eq,fit,h.valid,resolved,calls dir,keys⟩,
    done,names,domain,checks,order⟩

end Submitted
end ByteOracle.Xof

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

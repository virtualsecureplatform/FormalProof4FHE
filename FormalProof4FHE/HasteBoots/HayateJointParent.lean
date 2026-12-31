module
public import FormalProof4FHE.HasteBoots.HayateJointBatch
public import FormalProof4FHE.HasteBoots.HayateDeferredTop

@[expose] public section
/-! Feed the extracted base-field matrix to the existing deferred
stage parser. This preserves the physical evaluation order, optional
NTT, and the recombination of omitted and repeated logical rows. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateProfiles (Tape)
open HayateCandidates.Book (unionRisk union_count)
open HayateQuantumBatchFold
open HayateChecks (Log Safe draw)
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

namespace Batch

open WhirParameters
open NativeRootMessage (Digest)
open HayateReadOpening (Entry)
open HayateDeferredParser (dimension readEntry)
open HayateDeferredLayout (Source readSource)
open HayateDeferredStages (Valid)
open HayateHistory (Page)

variable {i : Fin 6} {n s m q w : ℕ} {a : Setup}

def bank (u : Matrix i n) : WhirBatchFold.Bank Goldilocks n :=
  fun j k => if h : k < (stage i).K then u ⟨k,h⟩ j else 0

def entry {d : ℕ} (p : Trace d s m n q w) : Entry n := ⟨⟨s,m,q,w⟩,p.req⟩

theorem correct {p : Trace (stage i).K.log2 s m n q w} {u : Matrix i n}
    (ok : p.valid (tuple u)) :
    HayateDeferredEval.Correct (entry p) (bank u) (stage i).K.log2 := by
  intro j k
  refine (ok j k).trans ?_
  unfold HayateBatchFold.Requests.values WhirSharedSumcheck.dot
  refine sum_congr rfl fun b hb => ?_
  have lt : b < (stage i).K := (mem_range.mp hb).trans_eq (all_samples i).1
  have eq := coefficient u (p.req.addr j) ⟨b,lt⟩
  dsimp only [Trace.rows,entry,HayateDeferredEval.embed,bank]
  rw [eq,dite_eq_left lt]
  rfl

def answers (plan : HayateReadRows.Plan n) (ctx : Digest) (lift : Bool)
    (page : Page) (u : Matrix i n) :=
  ∃ source : Source plan, readSource plan ctx lift page = some source ∧
    ∃ h : HayateDeferredStages.Valid source lift, HayateDeferredTop.TrueAnswers (bank u) source h

theorem parent {p : Trace (stage i).K.log2 s m n q w}
    {plan : HayateReadRows.Plan n} {ctx : Digest} {lift : Bool} {gates : ℕ} {page : Page}
    (dim : dimension lift = (stage i).K.log2)
    (parsed : readEntry plan ctx lift gates page = some (entry p))
    {u : Matrix i n} (ok : p.valid (tuple u)) : answers plan ctx lift page u := by
  refine HayateDeferredTop.parent (bank u) parsed ?_
  rw [dim]
  exact correct ok

open Wire Wire.Replay Verifier

theorem from_packet {child : Plan K} {tail : Route child} {l : Plan.Layout (P a i) child}
    {pf : Verifier.Packet i tail} {src : PublicCoin.Source PublicCoin.Response (.step l tail)}
    {api : Backend} {f : Feed} {role : Bool} {b : Registry}
    {p : Trace (stage i).K.log2 s m (pf.width.val+1) q w}
    {plan : HayateReadRows.Plan (pf.width.val+1)} {ctx : Digest} {lift : Bool} {gates : ℕ}
    {page : Page} {log : Log}
    (good : Good liveRoots a) (first : i = 0 ∨ i = 2)
    (safe : Safe log) (pass : verified a (pf.layout.source i b.cache) p log)
    (dim : dimension lift = (stage i).K.log2)
    (parsed : readEntry plan ctx lift gates page = some (entry p))
    (point : PointMatches p pf.point) (values : pf.targets = p.opened)
    (openOK : pf.found src api f role b) :
    ∃ u ∈ book a i (pf.layout.source i b.cache), answers plan ctx lift page u ∧
      ∀ r : Fin (pf.width.val+1), ∀ v : Input i → Goldilocks,
        (∀ j, pf.layout.source i b.cache j r = baseCode liveRoots a i j v) →
          (fun k => u k r) = v := by
  obtain ⟨z,_,success⟩ := openOK
  rw [values] at success
  obtain ⟨u,⟨mem,valid,_⟩,_⟩ := extract a _ p good first safe pass point success
  refine ⟨u,mem,parent dim parsed valid,?_⟩
  simp only [book,ite_eq_left (bound good first _)] at mem
  exact known_row good mem

end Batch

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

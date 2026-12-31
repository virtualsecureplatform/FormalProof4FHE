module
public import FormalProof4FHE.HasteBoots.HayateJointRole
public import FormalProof4FHE.HasteBoots.HayateJointIssued

@[expose] public section
/-! Bridge the two independent replays at the exact opening point
and vector of values. The OOD answers determine the matrix. Neither
the matrix nor a consistency witness is supplied by the verifier. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields HayateDesign
open HayateGoldSix (K)
open HayateSparse (Trace)
open HayateBundles (Tuple)
open HayateReadOpening (Entry)
open HayateCubic (Pool)
open HayateChecks (Log Safe)
open HayateScript (Script Runs)
open HayateRouting (native)
open HayateBase (up phi)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace Circuit

open HayateAtomic (V)
open HayatePacked (nodes Shape)
open HayateMatrix (Source Certificate Point)
open HayateRegistry (Registry)
open HayateGkr (Output)
open HayateEquality (Track)

variable {r d t n g j : ℕ} {xs ys : List Bool} {X Y J T : Type}

variable {a : Setup} {i : Fin 6} {log : Log}

structure Channel (i : Fin 6) (r : ℕ) where
  word : Word i r
  point : Joint.Point i
  values : Scales r Ext

namespace Channel

def opened (c : Channel i r) (a : Setup) :=
  ∃ z reply, success liveRoots a i c.word (weights i c.point) c.values z reply

open Wire Wire.Replay PublicCoin

variable {child : Plan K} {tail : Route child}

def packet (pf : Verifier.Packet i tail) (b : Wire.Registry) :
    Channel i (pf.width.val+1) :=
  ⟨pf.layout.source i b.cache,pf.point,pf.targets⟩

theorem extracted {l : Plan.Layout (Verifier.P a i) child} {pf : Verifier.Packet i tail}
    {src : PublicCoin.Source PublicCoin.Response (.step l tail)}
    {api : Backend} {f : Feed} {role : Bool} {b : Wire.Registry}
    (h : pf.found src api f role b) : (packet pf b).opened a := by
  obtain ⟨z,_,ok⟩ := h
  exact ⟨z,pf.answers,ok⟩

end Channel

namespace Role

variable (v : Role r (stage i).K.log2 g j n X Y xs ys) (z : Result X Y j n)
    (c : Channel i r)

def verifies (a : Setup) (log : Log) :=
  Runs log (v.play (pool a i c.word)) z ∧
    (v.retry z ∨ ∃ s m q w, ∃ b : HayateBatchScript.Batch (stage i).K.log2 s m r q w,
      ∃ p : Trace (stage i).K.log2 s m r q w,
        Runs log (Batch.program a c.word b) p ∧
        p.finalState.check ∧ Batch.PointMatches p c.point ∧ c.values = p.opened ∧
        v.checks (pool a i c.word) z (Batch.entry p) ∧ v.located z c.word (Batch.entry p))

theorem authenticated (good : Good liveRoots a) (first : i = 0 ∨ i = 2)
    (safe : Safe log) (pass : v.verifies z c a log) (opened : c.opened a) :
    ∃ u ∈ (pool a i c.word).list, v.holds (pool a i c.word) z u := by
  obtain ⟨run,h⟩ := pass
  obtain ⟨_,_,_,_,b,p,batch,terminal,point,values,checked,linked⟩ :=
    h.resolve_left (v.clean _ z safe run)
  have reader := (Batch.recorded a c.word b batch).2.2.2
  obtain ⟨pts,reply,success⟩ := opened
  rw [values] at success
  obtain ⟨u,⟨hu,hv,_⟩,_⟩ := Batch.extract a c.word p good first safe
    ⟨reader,terminal⟩ point success
  have mem : Batch.tuple u ∈ (pool a i c.word).list := mem_image_of_mem _ hu
  exact ⟨_,mem,v.recover z good safe run checked linked mem (native_tuple u) hv⟩

end Role
end Circuit

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

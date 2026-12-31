module
public import FormalProof4FHE.HasteBoots.HayateJointPrediction

@[expose] public section
/-! Connect the visible commitment list to the issued directory
and public key rows. A single prefix supplies the entire word. Either
all slots have appeared, or the deferred witness test predicts the rest. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire Wire.Replay HayateDesign NativeFields
open NativeRootMessage (Digest)
open WhirTableSlots (Tables)
open HayateSide (Memory)
open HayateConsistency (Log seen)
open HayateDatabase (cache)
open Wire.Replay.Honest (Stored tree root)
open HayateGoldSix (K)
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {X : Type} {enc : X ↪ Bytes} {log : Log X} {d : Memory X}
    {a : Setup} {i : Fin 6} {t cap r : ℕ} {H : Hash}

namespace Early

open HayateJointOrder (Witness)
open HayateDelayed (Plan)
open WhirMultiProof (Cache)
open HayateDatabase (Probe)

structure Header where
  size : ℕ
  data : Preview size

def Header.probe (p : Header) (rest : SetupTail) (i : Fin 6) (r : ℕ) :
    Probe (Option (Word i r)) (2^32) :=
  if h : p.size ≤ 1024 then p.data.probe h rest i r
  else HayateFollow.constant _ none

def Display (p : Header) (u : Tables t) :=
  p = ⟨_,Preview.full u.commit⟩ ∨
  ∃ (e : HayateDelayed.Plan) (late : ℕ), 0 < e.early ∧ t = e.early + e.keys + late ∧
    (0 < late → Witness e late u.desc) ∧ p = ⟨_,Preview.delayed e u.commit⟩

theorem Display.shows {p : Header} {u : Tables t} {b : Registry} {l : Layout r}
    {ok : WhirTableSlots.Valid u cap} {fit : cap < 2^64} (h : Display p u)
    (checked : Directory.resolved u ok fit b)
    (same : Seed.result u ok = ⟨r,l⟩) : p.data.explains b l := by
  rcases h with rfl|⟨e,late,pos,len,group,rfl⟩
  · exact ⟨u,_,ok,Preview.ready checked,same⟩
  exact ⟨u,_,ok,Preview.visible checked pos len group,same⟩

def Recorded (p : Header) (enc : X ↪ Bytes) (log : Log X) (l : Layout r) :=
  ∃ t cap, ∃ u : Tables t, ∃ ok : WhirTableSlots.Valid u cap, ∃ fit : cap < 2^64,
    ∃ H : Hash, Directory.resolve u ok fit H ∧ logged enc log H (Directory.queries u ok fit H) ∧
      Display p u ∧ Seed.result u ok = ⟨r,l⟩

theorem Recorded.recover {p : Header} {l : Layout r} (h : Recorded p enc log l)
    (record : seen log d) (free : d.CollisionFree) (rest : SetupTail)
    (cap : r ≤ 1024) (depth : FirstDepth i) :
    (p.probe rest i r).read (cache enc d) = some (l.source i (cache enc d)) := by
  obtain ⟨_,_,_,_,_,_,ok,calls,vis,e⟩ := h
  have announced := vis.shows (Directory.resolve.bound _ _ _ ok calls record rest free) e
  have small := Preview.few announced cap
  rw [Header.probe,dite_eq_left small]
  exact Preview.recover announced small cap depth

end Early

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

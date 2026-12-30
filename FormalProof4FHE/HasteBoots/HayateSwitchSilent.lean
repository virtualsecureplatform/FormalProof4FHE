module
public import FormalProof4FHE.HasteBoots.HayateSwitchDomains

@[expose] public section
/-! The initial statement produces exactly three binds. Neither weight
preparation nor authentication can add a transcript frame or address
a challenge input. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

namespace Wire
open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest payload)
open NativeTranscript (utf8)
open TranscriptFrame (littleEndian sized)
open WhirMultiProof (Raw Cache raw raw_inj raw_len array array_len array_inj)

open PublicCoin

set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

open WhirMultiProof (Adds Collision Safe)
open WhirCacheAgreement (Extends)
open HayateDatabase (Probe)
open HayateFollow (Decoder)

variable {m n : ℕ} {old final : Cache}
open HayateDesign

namespace Replay

open HayateGoldSix NativeFields Plan

variable {b : Registry} {H : Hash} {names : Names} {f : Feed} {style : Metadata}
    {s : Cursor} {d : ℕ} {p q : Plan K}
variable {api : Backend} {names' : List Byte} {xs ys : List Bytes} {r t : List Byte}

def weightTag : Mode → Byte
  | .direct => 1
  | .chunked => 13

namespace Trace


theorem statement (H : Hash) (q : Statement) :
    Trace (chronological (q.inputs H)) [0,weightTag q.mode,2] := by
  rcases q with ⟨setup,root,mode,w,v⟩
  cases mode with
  | direct =>
    exact frames _ _ _ (frames _ _ _ (one _ _ _))
  | chunked =>
    have prefixLog : Trace (blocks w ++ [vector H w]) [] := (blocks_ok w).append (vec H w)
    exact prefixLog.append (frames _ _ _ (frames _ _ _ (one _ _ _)))

theorem opening {route : Route p} (pf : Packet route) (H : Hash) (rest : SetupTail) (role : Bool) :
    Trace (pf.start H rest role).queries [0,weightTag pf.style.mode,2] :=
  cons (setup role (rest role)) (statement H (pf.header _))

variable {root : Digest}

theorem nodes {d level : ℕ} {entries : List WhirMultiProof.Entry} {aux : List Digest}
    (accepted : api.run root d level entries aux = some xs) : Trace xs [] := by
  induction d generalizing level entries aux xs with
  | zero =>
    rw [Backend.run] at accepted
    split at accepted
    · cases Option.some.inj accepted; exact nil
    contradiction
  | succ d ih =>
    cases hg : WhirMultiProof.group entries aux with
    | none => simp [Backend.run,hg] at accepted
    | some g =>
      obtain ⟨gs,rest⟩ := g
      cases hm : api.run root d (level+1) (api.hashLevel (level+1) gs) rest with
      | none => simp [Backend.run,hg,hm] at accepted
      | some tail =>
        simp [Backend.run,hg,hm] at accepted
        subst xs
        have head : Trace (Backend.inputs (level+1) gs) [] := by
          apply quiet
          intro k hk
          obtain ⟨g,_,rfl⟩ := List.mem_map.mp hk
          exact node_key _ _ _
        exact head.append (ih hm)

theorem leaves {width : ℕ} {opened : ℕ → Column width} {ids : List ℕ} {aux : List Digest}
    (accepted : api.check opened root d ids aux = some xs) : Trace xs [] := by
  by_cases good : d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧
    (∀ i ∈ ids, i < 2^d) ∧ 0 < width
  · cases run : api.run root d 0 (ids.zip (api.groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,good,run] at accepted
    | some rest =>
      simp [Backend.check,guard,good,run] at accepted
      rw [ite_eq_left good.2.2.2.1] at accepted
      simp only [Option.bind_some,Option.some.injEq] at accepted
      subst xs
      have keys : Trace (leafInputs opened ids) [] := by
        apply quiet
        intro x hx
        obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
        exact leaf_key _ _
      exact keys.append (nodes run)
  · simp [Backend.check,guard,good] at accepted

theorem auth {fmt : Format p} {op : Sparse} {ids : p.Draws}
    (h : fmt.authenticate api op root ids = some xs) : Trace xs [] := by
  unfold Format.authenticate Backend.authenticate at h
  split at h
  · exact leaves h
  contradiction

end Trace

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

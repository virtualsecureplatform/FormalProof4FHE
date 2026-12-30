module
public import FormalProof4FHE.HasteBoots.HayateSwitchLength

@[expose] public section
/-! A lookup at the current digest recovers its public prefix after replacing
the current challenge by zero. Only earlier addresses of the same run
are used. The restriction retains the needed records for those addresses. -/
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

abbrev Program (a : Setup) := joint liveRoots a
abbrev Address (a : Setup) := (Program a).Addr
abbrev Proof (a : Setup) := Metadata × (Program a).Play
abbrev Coins := Digest → Response

def labels (b : Registry) (a : Setup) : (Program a).Names Digest (Proof a) :=
  b.transcript (g := liveRoots) (a := a) Prod.fst Prod.snd

variable {a : Setup} {b : Registry} {w : Proof a} {t u : Address a} {f : Coins}
    {s : Finset Digest} {i j : ℕ}

def path (b : Registry) (w : Proof a) (t : Address a) :=
  (branchCode b liveRoots a t.1).frames w.1 t.2

def atIndex (b : Registry) (f : Coins) (w : Proof a) :=
  (Program a).locate w.2 (f ∘ (labels b a).name w)

def registered (b : Registry) (f : Coins) (w : Proof a) :=
  ∀ i < 25, ∀ t, atIndex b f w i = some t → (labels b a).valid w t

theorem length (h : (labels b a).valid w t) :
    (path b w t).length ≤ Retained.maxFrames t.1 :=
  (Retained.branch_retained (s := ∅) liveRoots a h.2.seeded).cap _ _

theorem captures (h : (labels b a).valid w t) :
    b.kept ((window 256 ((labels b a).name w t)).keys b.cache) t.1 (path b w t) :=
  Registry.capture h.2 ((length h).trans (Retained.max_le _))

theorem retained (h : (labels b a).valid w t) (keys : b.kept s t.1 (path b w t)) :
    (labels (b.cut s) a).valid w t ∧
    (labels (b.cut s) a).name w t = (labels b a).name w t := by
  obtain ⟨ok,frames⟩ := (Retained.branch_retained (s := s) liveRoots a h.2.seeded).same
    w.1 t.2 h.1 keys
  obtain ⟨eq,rec⟩ := Registry.retains_chain h.2 keys
  change path (b.cut s) w t = path b w t at frames
  refine ⟨⟨ok,?_⟩,?_⟩
  · change (b.cut s).Recorded t.1 (path (b.cut s) w t)
    rw [frames]
    exact rec
  · change (b.cut s).run t.1 (path (b.cut s) w t) = _
    rw [frames]
    exact eq


theorem earlier (ij : i < j) (hi : atIndex b f w i = some u) (hj : atIndex b f w j = some t)
    (valid : (labels b a).valid w t) :
    u.1 = t.1 ∧ path b w u <+: path b w t := by
  unfold atIndex Program PublicCoin.joint at hi hj
  rw [Dialogue.locate] at hi hj
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hj
  have info := Retained.branch_retained (s := ∅) liveRoots a valid.2.seeded
  exact ⟨rfl,info.prior w.1 _ _ i j x y ij hx hy⟩

theorem cleared (reg : registered b f w) (hi : i < 25) (loc : atIndex b f w i = some t)
    (keys : b.kept s t.1 (path b w t)) :
    atIndex (b.cut s) (Function.update f ((labels b a).name w t) 0) w i = some t := by
  refine Eq.trans (Dialogue.replay (Program a) w.2 i (f ∘ (labels b a).name w) _ ?_).symm loc
  intro j hj u hu
  have valid := reg i hi t loc
  have prior := reg j (hj.trans hi) u hu
  obtain ⟨role,pre⟩ := earlier hj hu loc valid
  have kept : b.kept s u.1 (path b w u) := by
    rw [role]
    exact Registry.kept_prefix keys pre
  have eq := (retained prior kept).2
  have ne : (labels b a).name w u ≠ (labels b a).name w t := by
    intro same
    have level := (labels b a).phase _ _ _ _ prior valid same
    rw [(Dialogue.located _ _ _ _ hu).1,(Dialogue.located _ _ _ _ loc).1] at level
    exact hj.ne level
  simp only [Function.comp_apply,eq,Function.update_of_ne ne]

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

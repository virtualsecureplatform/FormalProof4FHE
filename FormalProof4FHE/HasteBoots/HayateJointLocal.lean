module
public import FormalProof4FHE.HasteBoots.HayateJointRetention
public import FormalProof4FHE.HasteBoots.HayateSwitchLedger

@[expose] public section
/-! Local recovery for the joint verifier with 1536 Goldilocks
limbs per response. This includes both measured two-gate directories.
Twenty-five locations allow reuse of the common accounting bound. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Wire HayateDesign PublicCoin
open NativeRootMessage (Digest)
open Wire.Replay (Coins Names SetupTail Ledger)
open HayateDatabase (Probe cache)
open WhirMultiProof (Cache Collision)
open HayateProbeFinding (Rule)
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 1024

namespace ReplayJoint

abbrev Program (a : Setup) := program (standard a)
abbrev Addr (a : Setup) := (Program a).Addr
abbrev Proof (a : Setup) := Metadata × (Program a).Play

def labels (parse : Parse) (b : Registry) (a : Setup) : (Program a).Names Digest (Proof a) :=
  transcript parse b (standard a) Prod.fst Prod.snd

variable {a : Setup} {b : Registry} {w : Proof a} {t u : Addr a} {f : Coins}
    {s : Finset Digest} {i j : ℕ}

def path (parse : Parse) (b : Registry) (w : Proof a) (t : Addr a) :=
  (codec parse b (standard a) t.1).frames w.1 t.2

def atIndex (parse : Parse) (b : Registry) (f : Coins) (w : Proof a) :=
  (Program a).locate w.2 (f ∘ (labels parse b a).name w)

def valid (parse : Parse) (b : Registry) (f : Coins) (w : Proof a) :=
  ∀ i < 25, ∀ t, atIndex parse b f w i = some t → (labels parse b a).valid w t

variable {parse : Parse}

theorem captures (h : (labels parse b a).valid w t) :
    Kept parse b ((slice parse ((labels parse b a).name w t)).keys b.cache)
      t.1 (path parse b w t) :=
  capture parse h.2 ((retained_branch (s := ∅) (parse := parse) (b := b)
    (standard a) t.1).cap _ _)

theorem retained (h : (labels parse b a).valid w t)
    (keys : Kept parse b s t.1 (path parse b w t)) :
    (labels parse (b.cut s) a).valid w t ∧
    (labels parse (b.cut s) a).name w t = (labels parse b a).name w t := by
  obtain ⟨ok,frames⟩ := (retained_branch (s := s) (standard a) t.1).same w.1 t.2 h.1 keys
  obtain ⟨eq,rec⟩ := Registry.retains_chain h.2 keys.recs
  change path parse (b.cut s) w t = path parse b w t at frames
  refine ⟨⟨ok,?_⟩,?_⟩
  · change (b.cut s).Recorded t.1 (path parse (b.cut s) w t)
    rw [frames]
    exact rec
  · change (b.cut s).run t.1 (path parse (b.cut s) w t) = _
    rw [frames]
    exact eq

theorem earlier (ij : i < j) (hi : atIndex parse b f w i = some u)
    (hj : atIndex parse b f w j = some t) :
    u.1 = t.1 ∧ path parse b w u <+: path parse b w t := by
  unfold atIndex Program program at hi hj
  rw [Dialogue.locate] at hi hj
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp hi
  obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hj
  have info := retained_branch (parse := parse) (s := ∅) (b := b) (standard a) w.2.1
  exact ⟨rfl,info.prior w.1 _ _ i j x y ij hx hy⟩

theorem cleared (reg : valid parse b f w) (hi : i < 25) (loc : atIndex parse b f w i = some t)
    (keys : Kept parse b s t.1 (path parse b w t)) :
    atIndex parse (b.cut s) (Function.update f ((labels parse b a).name w t) 0) w i = some t := by
  refine Eq.trans (Dialogue.replay (Program a) w.2 i
    (f ∘ (labels parse b a).name w) _ ?_).symm loc
  intro j hj u hu
  have now := reg i hi t loc
  have prior := reg j (hj.trans hi) u hu
  obtain ⟨role,pre⟩ := earlier hj hu loc
  have kept : Kept parse b s u.1 (path parse b w u) := by
    rw [role]
    exact keys.before pre
  have eq := (retained prior kept).2
  have ne : (labels parse b a).name w u ≠ (labels parse b a).name w t := by
    intro same
    have level := (labels parse b a).phase _ _ _ _ prior now same
    rw [(Dialogue.located _ _ _ _ hu).1,(Dialogue.located _ _ _ _ loc).1] at level
    exact hj.ne level
  simp only [Function.comp_apply,eq,Function.update_of_ne ne]

end ReplayJoint

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint

module
public import FormalProof4FHE.HasteBoots.HayateRecheck
public import FormalProof4FHE.HasteBoots.HayateDraws

@[expose] public section
/-!
# Replaying compact proofs with different snapshots

The queried indices, the checked endpoints, the final polynomial
and the next claim depend only on the public messages, submitted
blocks and challenges. The access layer is allowed to change the
frozen words arbitrarily as long as the same replies still verify.
-/
namespace FormalProof4FHE.HasteBoots.HayateReplayPaths

open HayateGoldSix (K)
open HayateProfiles (Tape)
open HayateCandidates (Row)
open HayateSumcheck (Claim Bytes)
open HayateWhir (Frame)
open HayateWhirScript (round Proof)
open HayateBlocks (Access)
open HayateMultiproof (Opening)
open HayateFetch (advance)
open HayateDraws (folding)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 18500

variable {b k d t n : ℕ} {bs : List Bool} {old final : Cache}
    {p p' : Proof n bs} {f f' : Frame b k d t} {a a' : Access b k}

def Replays (old final : Cache) (u : Opening p) (v : Opening p') :=
  ∀ c l, u.verify old c l → v.verify final c l

structure Same (old final : Cache) (f f' : Frame b k d t) (a a' : Access b k) : Prop where
  msg : f.msg = f'.msg
  blocks : a.opened = a'.opened
  pass : ∀ ix, a.check old ix → a'.check final ix

theorem equation (h : Same old final f f' a a') (raw : Bytes k) (q : Tape) (y : Row) :
    HayateFetch.compare (round f raw q) a y = HayateFetch.compare (round f' raw q) a' y := by
  unfold HayateFetch.compare HayateFetch.fold
  rw [h.blocks]
  rfl

theorem state (h : Same old final f f' a a') (raw : Bytes k) (q : Tape) (c : Claim) :
    (round f raw q).state c = (round f' raw q).state c := by
  unfold HayateWhir.Round.state HayateWhirScript.round
  dsimp only
  rw [h.msg]

theorem recursive (h : Same old final f f' a a') (raw : Bytes k) (q : Tape) (c : Claim)
    (z : Tape) (y : K) (g : Tape) :
    advance (round f raw q) a c z y g = advance (round f' raw q) a' c z y g := by
  unfold advance HayateFetch.points HayateFetch.get HayateFetch.fold
  rw [state h,h.blocks]
  rfl

theorem last {w : a.frozen = f.word} {w' : a'.frozen = f'.word} {target : Row}
    (h : Same old final f f' a a') :
    Replays old final (.last f target a w) (.last f' target a' w') := by
  intro c l ok
  rw [Opening.verify,folding] at ok ⊢
  rw [equation h,state h,h.msg] at ok
  exact ⟨h.pass _ ok.1,ok.2⟩

theorem next {w : a.frozen = f.word} {w' : a'.frozen = f'.word} {y : K}
    {r r' : Proof d bs} {u : Opening r} {v : Opening r'}
    (h : Same old final f f' a a') (tail : Replays old final u v) :
    Replays old final (.next f y a w u) (.next f' y a' w' v) := by
  intro c l ok
  rw [Opening.verify,folding] at ok ⊢
  rw [recursive h,h.msg] at ok
  exact ⟨h.pass _ ok.1,ok.2.1,tail _ _ ok.2.2⟩

end
end FormalProof4FHE.HasteBoots.HayateReplayPaths

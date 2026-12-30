module
public import FormalProof4FHE.HasteBoots.HayateSwitchAgain

@[expose] public section
/-! A compositional replay lemma for deterministic executions. A successful
continuation returns both the identical cursor under the new hash and
agreement at every input already seen by its caller. -/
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
variable {api alt : Backend} {G : Hash} {keys : List Bytes} {root : Digest}


def Stable (H G : Hash) (run alt : Cursor → Outcome) :=
  ∀ s t, run s = .done t → EqualOn H G t.queries →
    EqualOn H G s.queries ∧ alt s = .done t

theorem same_feed (xs : List Frame) (same : EqualOn H G (Cursor.feed H s xs).queries) :
    EqualOn H G s.queries ∧ Cursor.feed G s xs = Cursor.feed H s xs := by
  induction xs generalizing s with
  | nil => exact ⟨same,rfl⟩
  | cons x xs ih =>
    rw [Cursor.feed] at same
    obtain ⟨all,eq⟩ := ih same
    have agree := all _ (List.mem_append_right _ List.mem_cons_self)
    refine ⟨all.left,?_⟩
    rw [Cursor.feed,Cursor.feed,agree]
    exact eq

namespace Stable

variable {run other : Cursor → Outcome} {X : Type} {coin : Sampler Response K}

theorem endTest (result : Prop) :
    Stable H G (fun s => if result then .done s else .reject)
      (fun s => if result then .done s else .reject) := by
  intro s t ht same
  refine ⟨?_,ht⟩
  split at ht
  · cases ht; exact same
  contradiction

theorem feed (xs : List Frame) (tail : Stable H G run other) :
    Stable H G (fun s => run (Cursor.feed H s xs)) (fun s => other (Cursor.feed G s xs)) := by
  intro s t ht same
  obtain ⟨part,done⟩ := tail _ _ ht same
  obtain ⟨ok,eq⟩ := same_feed xs part
  exact ⟨ok,(congrArg other eq).trans done⟩

theorem draw {read : Response → Option X} {k g : X → Cursor → Outcome} {xs : List Frame}
    (tail : ∀ x, Stable H G (k x) (g x)) :
    Stable H G (fun s => sample H f s xs read k) (fun s => sample G f s xs read g) := by
  intro s t ht same
  unfold sample at ht ⊢
  dsimp only at ht ⊢
  split at ht
  · contradiction
  · rename_i x eq
    obtain ⟨part,done⟩ := tail x _ _ ht same
    obtain ⟨ok,step⟩ := same_feed xs (s := s) (G := G) (H := H) part
    rw [step,eq]
    exact ⟨ok,done⟩

theorem bind_draw {read : Response → Option X} {k g : X → Cursor → Outcome}
    {pre xs : List Frame} (tail : ∀ x, Stable H G (k x) (g x)) :
    Stable H G (fun s => sample H f (Cursor.feed H s pre) xs read k)
      (fun s => sample G f (Cursor.feed G s pre) xs read g) :=
  feed pre (draw (f := f) (xs := xs) (read := read) tail)

theorem auth {fmt : Format p} {op : Sparse}
    {γ : Fin p.d → K} {ids : p.Draws} {k g : (p.Col → K) → Cursor → Outcome}
    (tail : ∀ y, Stable api.hash alt.hash (k y) (g y)) :
    Stable api.hash alt.hash (fun s => inspectColumns api fmt root op γ ids s k)
      (fun s => inspectColumns alt fmt root op γ ids s g) := by
  intro s t ht same
  unfold inspectColumns at ht ⊢
  split at ht
  · contradiction
  · rename_i keys ok
    obtain ⟨part,done⟩ := tail _ _ _ ht same
    rw [authenticate_again ok part.right]
    exact ⟨part.left,done⟩

theorem scalar_steps (d : ℕ) (v : K) (polys : Fin d → Poly2 K)
    {k g : (Fin d → K) → K → Cursor → Outcome}
    (tail : ∀ γ value, Stable H G (k γ value) (g γ value)) :
    Stable H G (fun s => scalars H f coin d s v polys k)
      (fun s => scalars G f coin d s v polys g) := by
  induction d generalizing v with
  | zero => exact tail _ _
  | succ d ih =>
    simp only [scalars]
    exact bind_draw fun z => ih _ _ fun γ => tail (Fin.cons z γ)

end Stable

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

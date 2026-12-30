module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadHonest
public import FormalProof4FHE.HasteBoots.HayateSwitchTrueHash

@[expose] public section
/-! Replaying an accepted proof on the same logged inputs preserves
the honest root, the first set of sampled points and the claimed answers. -/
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
namespace Honest


variable {a : Setup} {G : Hash} {width : ℕ} {cols : ℕ → Column width}
    {api alt : Backend} {rest : SetupTail} {role : Bool}


theorem node_again (same : EqualOn H G (tree H cols d))
    (k h i : ℕ) (eq : k + h = d) (lt : i < 2^h) :
    G (input G cols k i) = H (input H cols k i) := by
  have key (k h i : ℕ) (eq : k + h = d) (lt : i < 2^h) :=
    same (input H cols k i) (List.mem_flatMap.mpr ⟨h,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨i,List.mem_range.mpr lt,by rw [show d-h = k by omega]⟩⟩)
  induction k generalizing h i with
  | zero => exact key _ _ _ eq lt
  | succ k ih =>
    have step := key _ _ _ eq lt
    rw [input] at step ⊢
    rw [ih (h+1) (2*i) (by omega) (by rw [pow_succ]; omega),
      ih (h+1) (2*i+1) (by omega) (by rw [pow_succ]; omega)]
    exact step

theorem root_again (same : EqualOn H G (tree H cols d)) :
    root G cols d = root H cols d :=
  node_again same d 0 0 rfl (by decide)

theorem Case.rooted_again {c : Case a} (same : EqualOn H G (c.calls H)) :
    c.rooted G ↔ c.rooted H := by
  unfold Case at c
  cases c with
  | inl t =>
    obtain ⟨msg,pf⟩ := t
    have eq := root_again (H := H) (G := G) (d := (stage 0).N.log2)
      (cols := columns a 0 msg) same
    simp only [rooted,commit,eq]
  | inr t =>
    obtain ⟨msg,pf⟩ := t
    have eq := root_again (H := H) (G := G) (d := (stage 2).N.log2)
      (cols := columns a 2 msg) same
    simp only [rooted,commit,eq]

theorem first_again {r : Route p} {pf : Packet r} {src : Source Response r}
    {fmt : r.Format Goldilocks} (done : pf.verify src fmt api f rest role = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    Packet.points src alt f (pf.start alt.hash rest role) =
      Packet.points src api f (pf.start api.hash rest role) := by
  let after := fun (u : Backend) (z : p.Points) (t : Cursor) =>
    rows u.hash f (Cursor.feed u.hash t [fieldFrame 6 (flatten pf.answers)]) p.d src.head fun γ =>
      verifyBody u f pf.style src.coin r fmt src.steps pf.body (prime p) 0
        ⟨z,pf.answers,γ,combine γ pf.targets,Residual.start Goldilocks pf.weights⟩
  have h (z : p.Points) : Stable api.hash alt.hash (after api z) (after alt z) :=
    Stable.bind_rows _ _ fun _ => Stable.body _ _ _ _ _ _ _
  let start := pf.start api.hash rest role
  let req := [request 3 (p.m*p.t)]
  change sample api.hash f start req (first (s := r) src.steps).points.read (after api) =
    .done s at done
  unfold sample at done
  dsimp only at done
  split at done
  · contradiction
  · rename_i z eq
    have part := (h z _ _ done same).1
    obtain ⟨prev,step⟩ := same_feed req (s := start) (H := api.hash) (G := alt.hash) part
    have initial := EqualOn.start (pf := pf) (rest := rest) (role := role) prev
    rw [initial,Packet.points,Packet.points,step]

theorem accurate_again {i : Fin 6} {r : Route (plan (E := K) liveRoots a i)}
    {msg : BaseTable i} {pf : Packet r} {src : Source Response r} {fmt : r.Format Goldilocks}
    (done : pf.verify src fmt api f rest role = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    accurate msg pf src alt f rest role ↔ accurate msg pf src api f rest role := by
  unfold accurate
  rw [first_again done same]

theorem Case.correct_again {c : Case a} (done : c.proof.verify api f rest = .done s)
    (same : EqualOn api.hash alt.hash s.queries) :
    c.correct alt f rest ↔ c.correct api f rest := by
  unfold Case at c
  cases c with
  | inl t =>
    obtain ⟨msg,pf⟩ := t
    exact accurate_again (pf := pf) (msg := msg) (src := switchSource liveRoots a)
      (fmt := keyFormat liveRoots a) (role := false) (f := f) (rest := rest) done same
  | inr t =>
    obtain ⟨msg,pf⟩ := t
    exact accurate_again (pf := pf) (msg := msg) (src := rotateSource liveRoots a)
      (fmt := mainFormat liveRoots a) (role := true) (f := f) (rest := rest) done same


end Honest

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

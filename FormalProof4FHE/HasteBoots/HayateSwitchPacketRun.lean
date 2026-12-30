module
public import FormalProof4FHE.HasteBoots.HayateSwitchStart

@[expose] public section
/-! Opening a decoded proof. The verification algorithm is independent of
the frozen database. Only the soundness event refers to that database. -/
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


namespace Packet

variable {r : Route p} (pf : Packet r) (src : Source Response r) (fmt : r.Format Goldilocks)
    (api : Backend) (f : Feed)

def points (s : Cursor) :=
  f.get (first (s := r) src.steps).points.read
    (Cursor.feed api.hash s [request 3 (p.m*p.t)]).state

def run (s : Cursor) : Outcome :=
  sample api.hash f s [request 3 (p.m*p.t)] (first (s := r) src.steps).points.read fun z t =>
    let u := Cursor.feed api.hash t [fieldFrame 6 (flatten pf.answers)]
    rows api.hash f u p.d src.head fun γ =>
      verifyBody api f pf.style src.coin r fmt src.steps pf.body (prime p) 0
        ⟨z,pf.answers,γ,combine γ pf.targets,Residual.start Goldilocks pf.weights⟩

def verify (rest : SetupTail) (role : Bool) :=
  pf.run src fmt api f (pf.start api.hash rest role)

theorem opening {fail : p.Points → p.Replies → Prop}
    (h : Report b api.hash names (pf.run src fmt api f s))
    (wrong : ∀ z, points src api f s = some z → fail z pf.answers) :
    Certified b api.hash f names pf.style s
      (openingCode b src ((prime p).committed b (pf.style.roots 0)) pf.weights pf.targets fail) := by
  rw [run] at h
  rw [openingCode]
  refine Certified.draw h ?_
  intro z hz pass
  refine Certified.send pf.answers trivial ?_
  have finish := rows_ok (b := b) (style := pf.style) p.d src.head src.short
    (k := fun γ => script src.coin r src.steps
      (p.afterFold z ((prime p).committed b (pf.style.roots 0)) pf.answers pf.weights γ
        (combine γ pf.targets)))
    (c := fun γ => routeCode b src.coin r src.steps
      (p.afterFold z ((prime p).committed b (pf.style.roots 0)) pf.answers pf.weights γ
        (combine γ pf.targets)) 0) pass (by
      intro γ t body
      have checked := Certified.body (api := api) (f := f) (style := pf.style) (coin := src.coin)
        r fmt src.steps pf.body (prime p) 0
        ⟨z,pf.answers,γ,combine γ pf.targets,Residual.start Goldilocks pf.weights⟩ body
      simp only [View.dense] at checked
      rw [Residual.start_finish] at checked
      exact checked)
  exact ⟨finish.1,Follows.failure (wrong z hz) finish.2⟩

end Packet

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

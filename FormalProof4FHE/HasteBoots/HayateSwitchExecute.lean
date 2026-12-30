module
public import FormalProof4FHE.HasteBoots.HayateSwitchKeeps

@[expose] public section
/-! An accepting run of the sparse recursive verifier gives a path in the
full public-coin protocol. All its codeword interpretations use the same
database, chosen after the run. -/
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


namespace Certified

variable {api : Backend} {coin : Sampler Response K}

theorem columns {fmt : Format p} {root : Digest} {op : Sparse}
    {v : View p} {ids : p.Draws} {k : (p.Col → K) → Cursor → Outcome}
    {q : Script Response} {c : Codec Metadata q}
    (pass : Report b api.hash names (inspectColumns api fmt root op v.rows ids s k))
    (keeps : ∀ y t, Keeps b api.hash names t (k y t))
    (tail : ∀ y t, v.Matches y ids (fmt.committed b root) → Report b api.hash names (k y t) →
      Certified b api.hash f names style t c) :
    Certified b api.hash f names style s c := by
  unfold inspectColumns at pass
  split at pass
  · exact False.elim pass
  · rename_i keys auth
    obtain ⟨start,seen⟩ := Backed.record (keeps _ _ pass)
    exact ⟨start,(tail _ _ (observed v.rows auth seen) pass).2⟩

theorem body (r : Route p) (enc : r.Format Goldilocks) (c : Channels Response r)
    (pf : Body r) (fmt : Format p) (i : ℕ) (v : View p)
    (h : Report b api.hash names (verifyBody api f style coin r enc c pf fmt i v s)) :
    Certified b api.hash f names style s
      (routeCode b coin r c (v.dense (fmt.committed b (style.roots i))) i) := by
  induction r generalizing i s with
  | last =>
    rw [verifyBody] at h
    rw [routeCode]
    refine Certified.send pf.1 trivial ?_
    refine Certified.draw h ?_
    intro ids _ pass
    refine columns (v := v) pass (fun _ _ => Keeps.last _) ?_
    intro y t same ok
    split at ok
    · exact ⟨ok,Follows.finish ((same.end_iff enc pf.1).mp (by assumption))⟩
    · exact False.elim ok
  | @step p q l tail ih =>
    rw [verifyBody] at h
    rw [routeCode]
    refine Certified.send (word b q (style.roots (i+1))) rfl ?_
    refine Certified.draw h ?_
    intro z _ next
    refine Certified.send pf.1 trivial ?_
    refine Certified.draw next ?_
    intro ids _ pass
    refine columns (v := v) pass
      (fun _ _ => Keeps.sample_step fun _ _ => Keeps.scalar_steps _ _ _ fun _ _ _ =>
        Keeps.body _ _ _ _ _ _ _) ?_
    intro y t same ok
    rw [same.frames] at ok
    refine Certified.draw ok ?_
    intro β _ batched
    rw [same.batch_eq β] at batched
    refine scalars_ok _ _ _ _ batched ?_
    intro γ value u reduced
    have child := ih enc.2 c.2 pf.2.2.2 (sexticFmt q) (i+1)
      (v.advanceView enc.1.val enc.1.property y ids β z pf.1 γ value) reduced
    rw [same.to_child] at child
    exact child

end Certified

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

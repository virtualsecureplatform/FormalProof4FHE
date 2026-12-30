module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecSteps

@[expose] public section
/-! A verifier loop on the submitted lists. It consumes a child
root and a following round together. Only the terminal branch reads the
final table. Malformed list lengths yield rejection. The statement and
first response are handled by the entry point. -/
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

namespace Rust
open HayateGoldSix (K)
open NativeFields (Goldilocks)
variable {a : Setup} {p q : Plan K}
variable (api : Backend) (f : Feed) (coin : Sampler Response K) (last : List Sextic)


def loop : {p : Plan K} → (r : Route p) → r.Format Goldilocks → Channels Response r →
    Format p → Digest → List Digest → Round → List Round → View p → Cursor → Outcome
  | p,.last _,enc,c,fmt,root,[],x,[],v,s =>
    let t := Cursor.feed api.hash s [fieldFrame 12 (last.map value)]
    sample api.hash f t [request 4 p.count] c.ids.read fun ids t' =>
      inspect api fmt root x v.rows ids t' fun y u =>
        if v.endTest enc y ids (elems p.k last) then .done u else .reject
  | p,@Route.step _ _ _ q _ tail,enc,c,fmt,root,next::rs,x,u::xs,v,s =>
    let t := Cursor.feed api.hash s [⟨8,List.ofFn next⟩]
    sample api.hash f t [request 3 (q.m*q.t)] (first (s := tail) c.2).points.read fun z t' =>
      let w := Cursor.feed api.hash t' [fieldFrame 6 (u.answers.val.map value)]
      sample api.hash f w [request 4 p.count] c.1.ids.read fun ids w' =>
        inspect api fmt root x v.rows ids w' fun y b =>
          sample api.hash f b (batchFrames (v.sparse y) ids) (c.1.coeff ids).read fun β a =>
            let sum := v.batch y ids β
            let residual := enc.1.val.update v.residual (v.sparse y) ids β
            steps api f coin q.d u.polys.val a sum fun γ result =>
              loop tail enc.2 c.2 (sexticFmt q) next rs u xs
                ⟨z,u.response q,γ,result,residual.shrink enc.1.property.size enc.1.property.len γ⟩
  | _,_,_,_,_,_,_,_,_,_,_ => .reject

def aligned (style : Metadata) (i : ℕ) (root : Digest) (rs : List Digest) :=
  root = style.roots i ∧ ∀ (j : ℕ) (d : Digest), rs[j]? = some d → d = style.roots (i+1+j)

theorem initial (arg : Public) (pf : Proof) :
    aligned ⟨arg.mode,roots arg pf⟩ 0 arg.root pf.roots.val := by
  refine ⟨rfl,fun j d h => ?_⟩
  rw [Nat.add_comm (0+1)]
  simp only [roots,h,Option.getD_some]

theorem shift {style : Metadata} {i : ℕ} {root next : Digest} {rs : List Digest}
    (ok : aligned style i root (next::rs)) : aligned style (i+1) next rs := by
  refine ⟨ok.2 0 next rfl,fun j d h => ?_⟩
  rw [Nat.add_right_comm (i+1)]
  exact ok.2 (j+1) d (by simpa)

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

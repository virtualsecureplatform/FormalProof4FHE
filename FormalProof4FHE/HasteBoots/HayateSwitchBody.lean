module
public import FormalProof4FHE.HasteBoots.HayateSwitchTerminal

@[expose] public section
/-! The verifier after the initial row draw. Fixed decoded proof inputs have
the checked dimensions of the route. A Merkle opening consists of the
actual flat symbols and sibling list. No prover strategy or complete
oracle value table is supplied. -/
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


def Body : {p : Plan K} → Route p → Type
  | p,.last _ => p.Message × Sparse
  | _,@Route.step _ _ _ q _ tail =>
    q.Replies × Sparse × (Fin q.d → Poly2 K) × Body tail

def inspectColumns (api : Backend) (fmt : Format p) (root : Digest) (op : Sparse)
    (γ : Fin p.d → K) (ids : p.Draws) (s : Cursor)
    (k : (p.Col → K) → Cursor → Outcome) : Outcome :=
  match fmt.authenticate api op root ids with
  | none => .reject
  | some keys => k (fmt.observe op ids γ) (s.record keys)

def verifyBody (api : Backend) (f : Feed) (style : Metadata) (coin : Sampler Response K) :
    {p : Plan K} → (r : Route p) → r.Format Goldilocks → Channels Response r →
    Body r → Format p → ℕ → View p → Cursor → Outcome
  | p,.last _,enc,c,pf,fmt,i,v,s =>
    let t := Cursor.feed api.hash s [fieldFrame 12 (List.ofFn pf.1)]
    sample api.hash f t [request 4 p.count] c.ids.read fun ids t' =>
      inspectColumns api fmt (style.roots i) pf.2 v.rows ids t' fun y u =>
        if v.endTest enc y ids pf.1 then .done u else .reject
  | p,@Route.step _ _ _ q _ tail,enc,c,pf,fmt,i,v,s =>
    let t := Cursor.feed api.hash s [⟨8,List.ofFn (style.roots (i+1))⟩]
    sample api.hash f t [request 3 (q.m*q.t)] (first (s := tail) c.2).points.read fun z t' =>
      let u := Cursor.feed api.hash t' [fieldFrame 6 (flatten pf.1)]
      sample api.hash f u [request 4 p.count] c.1.ids.read fun ids u' =>
        inspectColumns api fmt (style.roots i) pf.2.1 v.rows ids u' fun y w =>
          sample api.hash f w (batchFrames (v.sparse y) ids) (c.1.coeff ids).read fun β w' =>
            scalars api.hash f coin q.d w' (v.batch y ids β) pf.2.2.1 fun γ value =>
              verifyBody api f style coin tail enc.2 c.2 pf.2.2.2 (sexticFmt q) (i+1)
                (v.advanceView enc.1.val enc.1.property y ids β z pf.1 γ value)

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

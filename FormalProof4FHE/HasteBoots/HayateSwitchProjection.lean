module
public import FormalProof4FHE.HasteBoots.HayateSwitchPreflight

@[expose] public section
/-! Place each submitted array in its dependent packet. Round i
authenticates the current root. The following round supplies the reply
matrix and polynomials for the fold into its new row count. -/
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


def roots (arg : Public) (pf : Proof) : ℕ → Digest
  | 0 => arg.root
  | i+1 => pf.roots.val[i]?.getD 0

def empty : Round := ⟨⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩,⟨[],by decide⟩⟩

def Round.response (x : Round) (p : Plan K) : p.Replies := replies p.t p.d x.answers.val

def body (last : List Sextic) : {p : Plan K} → (r : Route p) → Round → List Round → Body r
  | p,.last _,x,_ => (elems p.k last,x.opening)
  | _,@Route.step _ _ _ q _ t,x,xs =>
    let y := xs.headD empty
    (y.response q,x.opening,y.polysAt q.d,body last t y xs.tail)

def packet (r : Route p) (arg : Public) (pf : Proof) : Packet r :=
  let x := pf.rounds.val.headD empty
  ⟨⟨arg.mode,roots arg pf⟩,elems p.k arg.weights,targets p.d arg.targets,
    x.response p,body pf.table.val r x pf.rounds.val.tail⟩

def admitPacket (r : Route p) (arg : Public) (pf : Proof) : Option (Packet r) :=
  if preflight r arg pf then some (packet r arg pf) else none

def submit (a : Setup) (arg : Public) (pf : Proof) : Option (Decoded a) :=
  if arg.role then (admitPacket (rotation (E := K) liveRoots a) arg pf).map Sum.inr
  else (admitPacket (switching (E := K) liveRoots a) arg pf).map Sum.inl

def opening (a : Setup) (arg : Public) (x : Bytes) : Option (Decoded a) :=
  (parse x).bind (submit a arg)

theorem parsed {arg : Public} {x : Bytes} {pf : Decoded a} :
    opening a arg x = some pf ↔
      ∃ proof, codec.read x = some (proof,[]) ∧ submit a arg proof = some pf := by
  simp only [opening,Option.bind_eq_some_iff,parse_iff]

variable {r : Route p} {arg : Public} {pf : Proof}

theorem header (ok : preflight r arg pf) (seed : Digest) :
    (packet r arg pf).header seed =
      ⟨seed,arg.root,arg.mode,(arg.weights.map value).map sextic,
        (arg.targets.map value).map sextic⟩ := by
  simp only [Packet.header,packet,roots,elems_order ok.2.1,target_order ok.1]

theorem first_round (ok : preflight r arg pf) :
    ∃ x xs, pf.rounds.val = x::xs ∧ x.polys.val = [] ∧
      flatten (packet r arg pf).answers = x.answers.val.map value := by
  have eq := (preflight_iff.mp ok).2.2.2.2
  cases h : pf.rounds.val with
  | nil =>
    rw [h,List.map_nil] at eq
    exact False.elim (present r true eq.symm)
  | cons x xs =>
    rw [h] at eq
    obtain ⟨len,pc⟩ := first_sizes eq
    refine ⟨x,xs,rfl,List.length_eq_zero_iff.mp pc,?_⟩
    simp only [packet,h,List.headD_cons,Round.response,reply_order len]

theorem child_root (ok : preflight r arg pf) {i : ℕ} (le : i+1 < (schedule r true).length) :
    pf.roots.val[i]? = some ((packet r arg pf).style.roots (i+1)) := by
  have lt : i < pf.roots.val.length := by rw [ok.2.2.2.1]; omega
  simp only [packet,roots,List.getElem?_eq_getElem lt,Option.getD_some]

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

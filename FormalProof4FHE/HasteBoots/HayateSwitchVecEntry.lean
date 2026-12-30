module
public import FormalProof4FHE.HasteBoots.HayateSwitchVecRefine

@[expose] public section
/-! The entry point uses the statement's actual weight and target
slices. It starts with the public root, the first response and a dot
product over numbered rows. The remaining roots and rounds are consumed
together by the list loop. -/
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

variable {d : ℕ} (api : Backend) (f : Feed) (rest : SetupTail)
    (r : Route p) (src : Source Response r) (enc : r.Format Goldilocks)
    (arg : Public) (pf : Proof)


def beginAt : Cursor :=
  let key := setupInput arg.role (rest arg.role)
  let st : Statement := ⟨api.hash key,arg.root,arg.mode,
    (arg.weights.map value).map sextic,(arg.targets.map value).map sextic⟩
  ⟨st.start api.hash,key :: chronological (st.inputs api.hash),[]⟩

def firstValue (γ : Fin d → K) (xs : List Sextic) :=
  ∑ i : Fin (2^d), eqWeight γ (bits i) * elems (2^d) xs i

theorem firstValue_eq (γ : Fin d → K) (xs : List Sextic) :
    firstValue γ xs = combine γ (targets d xs) := by
  rw [combine,← (bitIndex d).sum_comp]
  simp only [targets,Equiv.symm_apply_apply]
  rfl

def launch (x : Round) (xs : List Round) : Outcome :=
  let s := beginAt api rest arg
  sample api.hash f s [request 3 (p.m*p.t)] (first (s := r) src.steps).points.read fun z t =>
    let u := Cursor.feed api.hash t [fieldFrame 6 (x.answers.val.map value)]
    rows api.hash f u p.d src.head fun γ =>
      loop api f src.coin pf.table.val r enc src.steps (prime p) arg.root pf.roots.val x xs
        ⟨z,x.response p,γ,firstValue γ arg.targets,
          Residual.start Goldilocks (elems p.k arg.weights)⟩

def verifyAt : Outcome :=
  if preflight r arg pf then
    match pf.rounds.val with
    | [] => .reject
    | x::xs => launch api f rest r src enc arg pf x xs
  else .reject

theorem launch_eq (ok : preflight r arg pf) (x : Round) (xs : List Round)
    (eq : pf.rounds.val = x::xs) :
    launch api f rest r src enc arg pf x xs =
      (packet r arg pf).verify src enc api f rest arg.role := by
  have shape := (preflight_iff.mp ok).2.2.2.2
  rw [eq] at shape
  have sizes := first_sizes shape
  have len : pf.roots.val.length = xs.length := by
    rw [ok.2.2.2.1,← ok.2.2.1,eq,List.length_cons,Nat.add_sub_cancel]
  have aligned := initial arg pf
  have step := loop_eq api f src.coin pf.table.val _ r enc src.steps (prime p)
    0 arg.root pf.roots.val x xs (start := true) (ok := aligned) (len := len)
    (shape := shape) (endLen := ok.2.2.2.2.1)
  have agree (v : View p) := funext (step v)
  rw [Packet.verify,Packet.run,Packet.start,header ok]
  simp only [launch,beginAt,packet,eq,List.headD_cons,List.tail_cons,firstValue_eq,agree,
    Round.response,reply_order sizes.1]

theorem verifyAt_eq :
    verifyAt api f rest r src enc arg pf =
      (admitPacket r arg pf).elim .reject (fun a => a.verify src enc api f rest arg.role) := by
  rw [verifyAt,admitPacket]
  split
  · rename_i ok
    split
    · rename_i h
      obtain ⟨x,xs,eq,_⟩ := first_round ok
      rw [eq] at h
      contradiction
    · rename_i x xs h
      exact launch_eq api f rest r src enc arg pf ok x xs h
  rfl

end Rust

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

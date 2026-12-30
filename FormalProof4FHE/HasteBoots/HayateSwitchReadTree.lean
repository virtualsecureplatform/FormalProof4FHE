module
public import FormalProof4FHE.HasteBoots.HayateSwitchAccess

@[expose] public section
/-! Run all the grouped Merkle reads as actual oracle calls. This
gives the exact outcome on malformed inputs too. The call count on a
successful path is bounded by the number of returned preimages. -/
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

open HayateWide (Reads)

variable {A Y : Type}

namespace Access
variable (I : Access A Y)

open WhirMultiProof (Entry Group group)
variable {root : Digest} {keys : List Bytes} {w : A → Y}

def nodes (root : Digest) : ℕ → ℕ → List Entry → List Digest → Reads A Y (Option (List Bytes))
  | 0,_,xs,aux => .done (if aux = [] ∧ xs = [(0,root)] then some [] else none)
  | d+1,l,xs,aux =>
    match group xs aux with
    | none => .done none
    | some (gs,rest) =>
      let ks := Backend.inputs (l+1) gs
      (I.many ks).bind fun hs =>
        (nodes root d (l+1) ((gs.map Prod.fst).zip hs) rest).bind fun more =>
          .done (more.map (ks ++ ·))

theorem level (w : A → Y) (l : ℕ) (gs : List Group) :
    (I.api w).hashLevel l gs =
      (gs.map Prod.fst).zip ((Backend.inputs l gs).map (I.hash w)) := by
  rw [Backend.hashLevel,Backend.groups_eq]; rfl

theorem nodes_eq (w : A → Y) (root : Digest) (d l : ℕ) (xs : List Entry) (aux : List Digest) :
    (I.nodes root d l xs aux).result w = (I.api w).run root d l xs aux := by
  induction d generalizing l xs aux with
  | zero => rfl
  | succ d ih =>
    cases hg : group xs aux with
    | none => simp [nodes,Backend.run,hg,Reads.result]
    | some g =>
      obtain ⟨gs,rest⟩ := g
      simp [nodes,hg,Backend.run,ih,Reads.result,level]
      cases (I.api w).run root d (l+1)
        ((gs.map Prod.fst).zip ((Backend.inputs (l+1) gs).map (I.hash w))) rest <;> rfl

theorem nodes_cost {l : ℕ} {xs : List Entry} {aux : List Digest}
    (pass : (I.api w).run root d l xs aux = some keys) :
    (I.nodes root d l xs aux).cost w ≤ keys.length := by
  induction d generalizing l xs aux keys with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    cases hg : group xs aux with
    | none => simp [Backend.run,hg] at pass
    | some g =>
      obtain ⟨gs,rest⟩ := g
      cases hm : (I.api w).run root d (l+1) ((I.api w).hashLevel (l+1) gs) rest with
      | none => simp [Backend.run,hg,hm] at pass
      | some tail =>
        simp [Backend.run,hg,hm] at pass
        subst keys
        simp only [nodes,hg,Reads.cost_bind,digests,Reads.cost,Nat.add_zero,List.length_append,
          ← I.level]
        exact Nat.add_le_add (I.many_cost _ _) (ih hm)


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

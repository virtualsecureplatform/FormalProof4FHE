module
public import FormalProof4FHE.HasteBoots.HayateSwitchReadTree

@[expose] public section
/-! Leaf requests use the same unpacking, order checks and
duplicate elimination as the verifier. Return the exact success or rejection. -/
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

variable {root : Digest} {keys : List Bytes} {w : A → Y}
    {width : ℕ} {ids : List ℕ} {aux : List Digest} {opened : ℕ → Column width}

def leaves (opened : ℕ → Column width) (root : Digest) (d : ℕ) (ids : List ℕ)
    (aux : List Digest) : Reads A Y (Option (List Bytes)) :=
  if d ≤ 32 ∧ ids ≠ [] ∧ ids.Pairwise (· < ·) ∧ (∀ i ∈ ids, i < 2^d) ∧ 0 < width then
    let xs := leafInputs opened ids
    (I.many xs).bind fun hs =>
      (I.nodes root d 0 (ids.zip hs) aux).bind fun more => .done (more.map (xs ++ ·))
  else .done none

theorem leaves_eq (w : A → Y) (opened : ℕ → Column width) (root : Digest)
    (d : ℕ) (ids : List ℕ) (aux : List Digest) :
    (I.leaves opened root d ids aux).result w = (I.api w).check opened root d ids aux := by
  unfold leaves Backend.check
  split
  · rename_i ok
    simp [guard,ok,Reads.result,nodes_eq,Backend.groups_eq]
    rw [ite_eq_left ok.2.2.2.1]
    change Option.map _ ((I.api w).run root d 0 (ids.zip ((leafInputs opened ids).map (I.hash w))) aux) = _
    rw [show (I.api w).hash = I.hash w from rfl]
    cases (I.api w).run root d 0 (ids.zip ((leafInputs opened ids).map (I.hash w))) aux <;> rfl
  · rename_i bad
    simp [guard,bad,Reads.result]

theorem leaves_cost (pass : (I.api w).check opened root d ids aux = some keys) :
    (I.leaves opened root d ids aux).cost w ≤ keys.length := by
  unfold leaves
  split
  · rename_i ok
    cases run : (I.api w).run root d 0 (ids.zip ((I.api w).groups (leafInputs opened ids))) aux with
    | none => simp [Backend.check,guard,ok,run] at pass
    | some rest =>
      simp [Backend.check,guard,ok,run] at pass
      rw [ite_eq_left ok.2.2.2.1] at pass
      simp only [Option.bind_some,Option.some.injEq] at pass
      subst keys
      rw [Backend.groups_eq] at run
      simp only [Reads.cost_bind,digests,Reads.cost,Nat.add_zero,List.length_append]
      exact Nat.add_le_add (I.many_cost _ _) (I.nodes_cost run)
  · exact Nat.zero_le _

def auth (fmt : Format p) (op : Sparse) (root : Digest) (ids : p.Draws) :=
  let js := Wire.positions ids
  if fmt.width * js.length = op.symbols.length then
    I.leaves (unpack fmt.width js op.symbols) root p.n.log2 js op.siblings
  else .done none

theorem auth_eq (w : A → Y) (fmt : Format p) (op : Sparse) (root : Digest) (ids : p.Draws) :
    (I.auth fmt op root ids).result w = fmt.authenticate (I.api w) op root ids := by
  simp only [auth,Format.authenticate,Backend.authenticate]
  split
  · exact I.leaves_eq _ _ _ _ _ _
  · rfl

theorem auth_cost {fmt : Format p} {op : Sparse} {ids : p.Draws}
    (pass : fmt.authenticate (I.api w) op root ids = some keys) :
    (I.auth fmt op root ids).cost w ≤ keys.length := by
  simp only [auth,Format.authenticate,Backend.authenticate] at *
  split at pass
  · rw [ite_eq_left (by assumption)]
    exact I.leaves_cost pass
  contradiction


end Access


end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

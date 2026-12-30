module
public import FormalProof4FHE.HasteBoots.HayateSwitchLocal
public import FormalProof4FHE.HasteBoots.HayateProbeFinding

@[expose] public section
/-! Local tests for the joint challenge and compressed hash experiment. A
basis outcome names a request digest. The test reads the bounded cache
slice and all challenge entries except the named one. -/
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

open HayateProbeFinding (Rule)

abbrev SetupTail := Bool → Bytes

variable {a : Setup} {b : Registry} {w : Proof a} {t : Address a} {f : Coins} {i : ℕ}

def explains (rest : SetupTail) (d : Digest) (f : Coins) (c : Cache) (t : Address a) :=
  ∃ free : ¬ Collision c, ∃ m,
    let r := labels (Registry.fromCache rest c free) a
    r.valid m t ∧ r.name m t = d ∧ (Program a).matchesPrefix (f ∘ r.name m) t

def read (a : Setup) (rest : SetupTail) (d : Digest) (f : Coins) (c : Cache) : Response → Prop :=
  if h : ∃ t : Address a, explains rest d f c t then (Program a).bad 25 h.choose
  else fun _ => False

theorem identified {rest : SetupTail} {d : Digest} {c : Cache}
    (h : explains rest d f c t) :
    read a rest d f c = (Program a).bad 25 t := by
  have yes : ∃ v : Address a, explains rest d f c v := ⟨t,h⟩
  rw [read,dite_eq_left yes]
  obtain ⟨free,m,valid,tag,prior⟩ := h
  obtain ⟨_,u,valid',tag',prior'⟩ := yes.choose_spec
  have eq := (labels (Registry.fromCache rest c free) a).unique f u yes.choose m t
    valid' valid (tag'.trans tag.symm) prior' prior
  rw [eq]

theorem recovered (reg : registered b f w) (hi : i < 25) (loc : atIndex b f w i = some t) :
    let d := (labels b a).name w t
    read a b.rest d (Function.update f d 0) ((inspect d).read b.cache) = (Program a).bad 25 t := by
  let d := (labels b a).name w t
  let s := (window 256 d).keys b.cache
  have valid := reg i hi t loc
  have keys := captures valid
  have loc' := cleared reg hi loc keys
  obtain ⟨ok,eq⟩ := retained valid keys
  apply identified
  exact ⟨restricted_free s b.unique,w,ok,eq,(Dialogue.located _ _ _ _ loc').2⟩


variable {V : Type}

def blank (f : Coins) (d : Digest) := Function.update f d 0

def rule (a : Setup) (rest : SetupTail) (name : V → Digest) : Rule Digest Response V where
  name := name
  read f d := (inspect d).map (read a rest d (blank f d))
  fixed f x y := by simp only [blank,Function.update_idem]

theorem rate_of_count {Y : Type} [Fintype Y] [Nonempty Y] {v : ℕ}
    (le : v * 2^266 ≤ Fintype.card Y) :
    (v : ℝ) / Fintype.card Y ≤ 1 / (2:ℝ)^266 := by
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast le

theorem cheap (a : Setup) (rest : SetupTail) (name : V → Digest) :
    (rule a rest name).cheap (1 / (2:ℝ)^266) := by
  intro f x old
  simp only [rule,Probe.map]
  apply rate_of_count
  unfold read
  split
  · rename_i h
    exact (Program a).small 25 h.choose
  · simp only [filter_false,card_empty,zero_mul,Nat.zero_le]

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

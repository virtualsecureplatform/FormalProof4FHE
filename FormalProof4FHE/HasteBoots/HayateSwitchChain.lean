module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodec
public import FormalProof4FHE.HasteBoots.HayateSwitchStatement

@[expose] public section
/-! Binding of recorded 512-bit SHAKE256 chains. Setup and chain inputs have disjoint
domain tags. The first dimension of the serialized setup separates the two
roles, even if all later setup bytes are arbitrary. -/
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

def setupInput (role : Bool) (rest : Input) :=
  utf8 "hayate/prs/setup/v1" ++ littleEndian 8 (if role then 262144 else 2048) ++ rest

theorem setup_role {x y : Bool} {s t : Input} (h : setupInput x s = setupInput y t) : x = y := by
  unfold setupInput at h
  have h' := List.append_cancel_left (List.append_inj h (by
    simp [TranscriptFrame.littleEndian_length])).1
  cases x <;> cases y <;> first | rfl | exact False.elim ((by decide +kernel : ¬_) h')

theorem setup_ne_chain (role : Bool) (s : Input) (d : Digest) (a : Byte) (u : Input) :
    setupInput role s ≠ chain d a u := by
  intro eq
  unfold setupInput chain at eq
  simp only [List.append_assoc] at eq
  have tags := (List.append_inj eq (by decide +kernel)).1
  exact (by decide +kernel : utf8 "hayate/prs/setup/v1" ≠ utf8 "hayate/prs/chain/v1") tags

structure Registry where
  hash : Hash
  rest : Bool → Input
  cache : Cache
  unique : ¬WhirMultiProof.Collision cache

namespace Registry

variable (b : Registry)

def has (x : Input) := b.cache x = some (b.hash x)

theorem inject {x y : Input} (hx : b.has x) (hy : b.has y) (eq : b.hash x = b.hash y) :
    x = y := by
  by_contra ne
  exact b.unique ⟨x,y,_,ne,hx,hy.trans (congrArg some eq.symm)⟩

theorem no_clash {xs : List Input} (seen : ∀ x ∈ xs, b.has x) : ¬ Clash b.hash xs := by
  rintro ⟨x,hx,y,hy,ne,h⟩
  exact ne (b.inject (seen _ hx) (seen _ hy) h)


def seed (role : Bool) := b.hash (setupInput role (b.rest role))

def run (role : Bool) (xs : List Frame) :=
  xs.foldl (fun d x => b.hash (chain d x.tag x.data)) (b.seed role)

theorem run_next (role : Bool) (xs : List Frame) (x : Frame) :
    b.run role (xs ++ [x]) = b.hash (chain (b.run role xs) x.tag x.data) := by
  simp [run]

inductive Recorded (role : Bool) : List Frame → Prop where
  | start (seen : b.has (setupInput role (b.rest role))) : Recorded role []
  | next {xs : List Frame} (old : Recorded role xs) (x : Frame)
      (seen : b.has (chain (b.run role xs) x.tag x.data)) : Recorded role (xs ++ [x])

theorem binding {r s : Bool} {xs ys : List Frame} (hx : b.Recorded r xs)
    (hy : b.Recorded s ys) (eq : b.run r xs = b.run s ys) : r = s ∧ xs = ys := by
  induction hx generalizing ys with
  | start seen =>
    cases hy with
    | start seen' => exact ⟨setup_role (b.inject seen seen' eq),rfl⟩
    | next _ _ last =>
      rw [run_next] at eq
      exact (setup_ne_chain _ _ _ _ _ (b.inject seen last eq)).elim
  | next old x last ih =>
    rw [run_next] at eq
    cases hy with
    | start seen => exact (setup_ne_chain _ _ _ _ _ (b.inject seen last eq.symm)).elim
    | next old' y last' =>
      rw [run_next] at eq
      obtain ⟨same,tag,data⟩ := chain_inj (b.inject last last' eq)
      obtain ⟨role,prev⟩ := ih old' same
      have h : x = y := by cases x; cases y; congr
      exact ⟨role,by rw [prev,h]⟩

end Registry
end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

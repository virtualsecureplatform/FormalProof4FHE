module
public import FormalProof4FHE.HasteBoots.HayateSwitchWire
public import FormalProof4FHE.HasteBoots.HayateSwitchNames

@[expose] public section
/-! Public-coin transcript encodings with recovering replay. A message can
use multiple bind frames. The count includes only requests that read XOF
bytes. A zero-length initial row request still advances the hash chain. -/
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

variable {Y S X : Type} [Fintype Y] [Fintype X] [Nonempty X] {D R : ℕ}
structure Frame where
  tag : Byte
  data : Input

def request (label : Byte) (n : ℕ) : Frame := ⟨label,littleEndian 8 n⟩

def Frame.calls (x : Frame) : ℕ :=
  if x.tag = 3 ∨ x.tag = 4 ∨ x.tag = 5 ∨ x.tag = 11 ∨
      (x.tag = 7 ∧ x.data ≠ littleEndian 8 0) then 1 else 0

def calls (xs : List Frame) := (xs.map Frame.calls).sum

theorem calls_append (xs ys : List Frame) : calls (xs ++ ys) = calls xs + calls ys := by
  simp [calls]

/-- Auxiliary data S contains the commitment names used by this proof. -/
structure Codec (S : Type) (p : Dialogue Y D R) where
  frames : S → p.Addr → List Frame
  valid : S → p.Addr → Prop
  count : ∀ s t, calls (frames s t) = p.depth t + 1
  recover : ∀ (f : List Frame → Y) s t u v, valid s t → valid u v → frames s t = frames u v →
    p.matchesPrefix (f ∘ frames s) t → p.matchesPrefix (f ∘ frames u) v → t = v

structure Encoding (S X : Type) where
  put : S → X → List Frame
  ok : S → X → Prop
  len : ∀ s x u y, (put s x).length = (put u y).length
  quiet : ∀ s x, calls (put s x) = 0
  inject : ∀ s x u y, ok s x → ok u y → put s x = put u y → x = y


namespace Codec

def finish (p : Prop) : Codec S (Dialogue.finish p : Dialogue Y D R) where
  frames _ t := nomatch t
  valid _ t := nomatch t
  count _ t := nomatch t
  recover _ _ t := nomatch t

def send {k : X → Dialogue Y D R} (e : Encoding S X) (c : ∀ x, Codec S (k x)) :
    Codec S (.send k) where
  frames s a := e.put s a.1 ++ (c a.1).frames s a.2
  valid s a := e.ok s a.1 ∧ (c a.1).valid s a.2
  count s a := by rw [calls_append,e.quiet,zero_add,(c a.1).count]; rfl
  recover f s t u v ht hv eq ct cv := by
    obtain ⟨x,t⟩ := t
    obtain ⟨y,v⟩ := v
    obtain ⟨same,rest⟩ := List.append_inj eq (e.len s x u y)
    have h := e.inject s x u y ht.1 hv.1 same
    subst y
    have h' : t = v := by
      apply (c x).recover (fun l => f (e.put s x ++ l)) s t u v ht.2 hv.2 rest ct
      rw [same]
      exact cv
    exact congrArg (Sigma.mk x) h'

def draw {r : Request Y X D R} {k : X → Dialogue Y D R}
    (pre : List Frame) (one : calls pre = 1) (c : ∀ x, Codec S (k x)) :
    Codec S (.draw r k) where
  frames s a := pre ++ a.elim [] fun t => (c t.1).frames s t.2
  valid s a := a.elim True fun t => (c t.1).valid s t.2
  count s a := by
    rw [calls_append,one]
    change Option (Σ x, (k x).Addr) at a
    cases a with
    | none => rfl
    | some t =>
      rw [Option.elim_some,(c _).count,add_comm]
      rfl
  recover f s t u v ht hv eq ct cv := by
    change Option (Σ x, (k x).Addr) at t v
    have rem := List.append_cancel_left eq
    cases t with
    | none =>
      cases v with
      | none => rfl
      | some v =>
        have len := congrArg calls rem
        rw [Option.elim_some,(c _).count] at len
        exact (Nat.succ_ne_zero _ len.symm).elim
    | some t =>
      cases v with
      | none =>
        have len := congrArg calls rem
        rw [Option.elim_some,(c _).count] at len
        exact (Nat.succ_ne_zero _ len).elim
      | some v =>
        obtain ⟨x,t⟩ := t
        obtain ⟨y,v⟩ := v
        have h : x = y := Option.some.inj (ct.1.symm.trans cv.1)
        subst y
        have h' := (c x).recover (fun l => f (pre ++ l)) s t u v ht hv rem ct.2 cv.2
        exact congrArg some (congrArg (Sigma.mk x) h')

end Codec

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

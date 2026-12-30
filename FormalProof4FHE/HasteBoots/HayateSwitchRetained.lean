module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightView
public import FormalProof4FHE.HasteBoots.HayateSwitchTranscript

@[expose] public section
/-! A single invariant for frame counts, prefix nesting and preservation of
messages by the restricted database. The previous frames are accumulated
in chain order, including frames that do not call the XOF. -/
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
variable {Y S X : Type} [Fintype Y] [Fintype X] [Nonempty X]
    {b : Registry} {s : Finset Digest} {role : Bool} {prev : S → List Frame} {l : ℕ}
structure Retained (b : Registry) (s : Finset Digest) (role : Bool) (prev : S → List Frame)
    {p : Script Y} (c c' : Codec S p) (n : ℕ) : Prop where
  cap : ∀ m t, (c.frames m t).length ≤ n
  prior : ∀ m (a : p.Play) f i j t u, i < j → p.locate a f i = some t →
    p.locate a f j = some u → c.frames m t <+: c.frames m u
  same : ∀ m t, c.valid m t → b.kept s role (prev m ++ c.frames m t) →
    c'.valid m t ∧ c'.frames m t = c.frames m t

structure Preserved (b : Registry) (s : Finset Digest) (role : Bool) (prev : S → List Frame)
    (e e' : Encoding S X) (n : ℕ) : Prop where
  cap : ∀ m x, (e.put m x).length ≤ n
  same : ∀ m x, e.ok m x → b.kept s role (prev m ++ e.put m x) →
    e'.ok m x ∧ e'.put m x = e.put m x

omit [Fintype X] [Nonempty X] in
theorem Preserved.copy (e : Encoding S X) (cap : ∀ m x, (e.put m x).length ≤ n) :
    Preserved b s role prev e e n := ⟨cap,fun _ _ h _ => ⟨h,rfl⟩⟩

theorem append_before {xs ys : List Frame} (xsPrec : xs <+: ys) (zs : List Frame) :
    zs ++ xs <+: zs ++ ys := by
  obtain ⟨us,rfl⟩ := xsPrec
  exact ⟨us,List.append_assoc _ _ _⟩

namespace Retained

theorem finish (p : Prop) :
    Retained (Y := Y) b s role prev (Codec.finish p) (Codec.finish p) n where
  cap _ t := nomatch t
  prior _ _ _ _ _ t := nomatch t
  same _ t := nomatch t

variable {k : X → Script Y} {c c' : ∀ x, Codec S (k x)}

theorem send {e e' : Encoding S X} (pres : Preserved b s role prev e e' l)
    (ih : ∀ x, Retained b s role (fun m => prev m ++ e.put m x) (c x) (c' x) n) :
    Retained b s role prev (Codec.send e c) (Codec.send e' c') (l+n) where
  cap m t := by
    rw [Codec.send,List.length_append]
    exact Nat.add_le_add (pres.cap _ _) ((ih _).cap _ _)
  prior m a f i j t u ij ht hu := by
    rw [Dialogue.locate] at ht hu
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ht
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hu
    exact append_before ((ih a.1).prior m _ _ _ _ _ _ ij hw hv) _
  same m t valid keep := by
    change b.kept s role (prev m ++ (e.put m t.1 ++ (c t.1).frames m t.2)) at keep
    rw [← List.append_assoc] at keep
    obtain ⟨one,p⟩ := pres.same m t.1 valid.1
      (Registry.kept_prefix keep (List.prefix_append _ _))
    obtain ⟨two,q⟩ := (ih t.1).same m t.2 valid.2 keep
    exact ⟨⟨one,two⟩,congrArg₂ (· ++ ·) p q⟩

theorem draw {r : Request Y X (2^268) (2^266)} (pre : List Frame) (one : calls pre = 1)
    (cap : pre.length ≤ l)
    (ih : ∀ x, Retained b s role (fun m => prev m ++ pre) (c x) (c' x) n) :
    Retained b s role prev (Codec.draw (r := r) pre one c) (Codec.draw pre one c') (l+n) where
  cap m t := by
    rw [Codec.draw,List.length_append]
    refine Nat.add_le_add cap ?_
    change Option (Σ x, (k x).Addr) at t
    cases t with
    | none => exact Nat.zero_le _
    | some t => exact (ih _).cap m t.2
  prior m a f i j t u ij ht hu := by
    cases i with
    | zero =>
      have : t = none := (Option.some.inj ht).symm
      subst t
      rw [Codec.draw]
      simp only [Option.elim_none,List.append_nil]
      exact List.prefix_append _ _
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        rw [Dialogue.locate] at ht hu
        obtain ⟨x,hx,ht⟩ := Option.bind_eq_some_iff.mp ht
        obtain ⟨y,hy,hu⟩ := Option.bind_eq_some_iff.mp hu
        obtain rfl := Option.some.inj (hx.symm.trans hy)
        obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp ht
        obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hu
        exact append_before ((ih x).prior m _ _ i j _ _ (by omega) hw hv) pre
  same m t valid keep := by
    change Option (Σ x, (k x).Addr) at t
    cases t with
    | none => exact ⟨trivial,rfl⟩
    | some t =>
      change b.kept s role (prev m ++ (pre ++ (c t.1).frames m t.2)) at keep
      rw [← List.append_assoc] at keep
      obtain ⟨ok,eq⟩ := (ih t.1).same m t.2 valid keep
      exact ⟨ok,congrArg (pre ++ ·) eq⟩

theorem before {p : Script Y} {c c' : Codec S p} (pre : List Frame) (quiet : calls pre = 0)
    (cap : pre.length ≤ l)
    (h : Retained b s role (fun m => prev m ++ pre) c c' n) :
    Retained b s role prev (Codec.before pre quiet c) (Codec.before pre quiet c') (l+n) where
  cap m t := by
    rw [Codec.before,List.length_append]
    exact Nat.add_le_add cap (h.cap _ _)
  prior m a f i j t u ij ht hu := append_before (h.prior m a f i j t u ij ht hu) _
  same m t valid keep := by
    change b.kept s role (prev m ++ (pre ++ c.frames m t)) at keep
    rw [← List.append_assoc] at keep
    obtain ⟨ok,eq⟩ := h.same m t valid keep
    exact ⟨ok,congrArg (pre ++ ·) eq⟩

end Retained

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

module
public import FormalProof4FHE.HasteBoots.HayateSwitchCursor

@[expose] public section
/-! Connect finite uniform challenge packets to any longer finite XOF
execution. The continuation can pack the retained words from the full
stream. There is no cap on rejections in a terminating Rust draw. -/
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


namespace Stream

open HayateTape (Word collect)
open NativeAtomicIndexLaw (blocks)

abbrev candidate := NativeFieldVectorFresh.candidate goldilocksModulus

def keep (xs : List Word) := xs.filterMap candidate

theorem cons_some {w : Word} {x : Goldilocks} (h : candidate w = some x) (xs : List Word) :
    keep (w::xs) = x :: keep xs := by simp [keep,h]

theorem cons_none {w : Word} (h : candidate w = none) (xs : List Word) :
    keep (w::xs) = keep xs := by simp [keep,h]

theorem collected (ws : Fin m → Word) (v : Fin n → Goldilocks) :
    collect m n ws = some v ↔ List.ofFn v <+: keep (List.ofFn ws) := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => simp [collect,Subsingleton.elim v Fin.elim0]
    | succ n => simp [collect,keep,List.ofFn_succ]
  | succ m ih =>
    cases n with
    | zero => simp [collect,Subsingleton.elim v Fin.elim0]
    | succ n =>
      rw [collect,List.ofFn_succ (f := ws)]
      change (match candidate (ws 0) with
        | none => collect m (n+1) (Fin.tail ws)
        | some x => (collect m n (Fin.tail ws)).map (Fin.cons x)) = some v ↔
        List.ofFn v <+: keep (ws 0 :: List.ofFn (Fin.tail ws))
      cases eq : candidate (ws 0) with
      | none =>
        rw [cons_none eq]
        exact ih _ _
      | some x =>
        rw [cons_some eq,List.ofFn_succ (f := v),List.cons_prefix_cons]
        constructor
        · intro h
          obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
          simpa only [Fin.cons_zero,Fin.cons_succ,eq_self,true_and] using
            (ih (Fin.tail ws) u).mp hu
        · rintro ⟨h,hv⟩
          subst x
          exact Option.map_eq_some_iff.mpr ⟨Fin.tail v, (ih (Fin.tail ws) (Fin.tail v)).mpr hv,Fin.cons_self_tail v⟩

def compact : List Word → (m : ℕ) → Fin m → Word
  | [],_ => 0
  | _::_,0 => Fin.elim0
  | w::ws,m+1 =>
    match candidate w with
    | none => compact ws (m+1)
    | some _ => Fin.cons w (compact ws m)

theorem sufficient {ws : List Word} {v : Fin n → Goldilocks} (fits : n ≤ m)
    (out : List.ofFn v <+: keep ws) :
    collect m n (compact ws m) = some v := by
  induction ws generalizing m n with
  | nil =>
    cases n
    · simp [collect,Subsingleton.elim v Fin.elim0]
    · simp [keep,List.ofFn_succ] at out
  | cons w ws ih =>
    cases n with
    | zero => simp [collect,Subsingleton.elim v Fin.elim0]
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [compact]
        cases eq : candidate w with
        | none =>
          rw [cons_none eq] at out
          exact ih fits out
        | some x =>
          rw [cons_some eq,List.ofFn_succ,List.cons_prefix_cons] at out
          obtain ⟨rfl,h⟩ := out
          simp only [collect,Fin.cons_zero,Fin.tail_cons]
          rw [show NativeFieldVectorFresh.candidate goldilocksModulus w = some (v 0) from eq]
          exact Option.map_eq_some_iff.mpr ⟨Fin.tail v,ih (m := m) (v := Fin.tail v) (by omega) h,
            Fin.cons_self_tail v⟩

def words (first : Coins) (rest : Digest → List Word) (d : Digest) :=
  List.ofFn (α := Word) (NativeAtomicIndexLaw.blocks responseWords (first d)) ++ rest d

def extended (first : Coins) (rest : Digest → List Word) : Feed :=
  ⟨first,fun d => (NativeAtomicIndexLaw.blocks responseWords).symm (compact (words first rest d) responseWords)⟩

variable {first : Coins} {rest : Digest → List Word} {key : Digest}

theorem agrees {v : Fin n → Goldilocks} (fits : n ≤ responseWords)
    (out : List.ofFn v <+: keep (words first rest key)) :
    (extended first rest).get (HayateTape.read n) key = some v := by
  have saved : HayateTape.read n ((extended first rest).more key) = some v := by
    unfold HayateTape.read
    have he : (NativeAtomicIndexLaw.blocks responseWords) ((extended first rest).more key) =
        compact (words first rest key) responseWords :=
      (NativeAtomicIndexLaw.blocks responseWords).apply_symm_apply _
    rw [he]
    exact sufficient fits out
  unfold Feed.get
  rw [saved]
  change (HayateTape.read n (first key)).or (some v) = some v
  cases eq : HayateTape.read n (first key) with
  | none => rfl
  | some u =>
    have earlier := (collected (m := responseWords) (NativeAtomicIndexLaw.blocks responseWords (first key)) u).mp eq
    have pre : List.ofFn u <+: keep (words first rest key) :=
      earlier.trans (List.IsPrefix.filterMap candidate (List.prefix_append _ (rest key)))
    have same : u = v := by
      apply List.ofFn_injective
      rw [List.prefix_iff_eq_take,List.length_ofFn] at pre out
      exact pre.trans out.symm
    rw [same]; rfl

theorem agrees_fields {X : Type} [Fintype X] [Nonempty X]
    (room : 32 * (n*6) + 320 ≤ 31 * responseWords) (e : (Fin n → K) ≃ X)
    {v : Fin (n*6) → Goldilocks} (out : List.ofFn v <+: keep (words first rest key)) :
    (extended first rest).get (fieldSampler room e).read key =
      some (e (CanonicalExtensionSampler.assemble HayateGoldSix.basis v)) := by
  have h := agrees (by omega) out
  let stream := extended first rest
  change (HayateTape.read (n*6) (stream.first key)).or
    (HayateTape.read (n*6) (stream.more key)) = some v at h
  simp only [Feed.get,fieldSampler,Sampler.of_law,PublicCoin.fields]
  cases eq : HayateTape.read (n*6) (stream.first key) with
  | none =>
    rw [eq] at h
    change HayateTape.read (n*6) (stream.more key) = some v at h
    rw [h]; rfl
  | some u =>
    rw [eq] at h
    cases Option.some.inj h
    rfl

end Stream

end Replay

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

module
public import FormalProof4FHE.HasteBoots.HayateSwitchBlocks
public import FormalProof4FHE.HasteBoots.WhirMultiProof

@[expose] public section
/-! Exact public weight encodings, including length framing, sextic coordinate order and the distinct absorption labels. -/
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

abbrev Sextic := Fin 6 → Raw
abbrev Hash := Input → Digest

def pack (a : Sextic) := array raw a
def fields (w : List Sextic) := w.flatMap pack

theorem pack_inj : Function.Injective pack := array_inj raw_len raw_inj

theorem pack_len (x : Sextic) : (pack x).length = 48 := array_len _ raw_len _


theorem fixed_inj {A : Type} {m : ℕ} {f : A → Input} (length : ∀ a, (f a).length = m)
    (positive : 0 < m) (inj : Function.Injective f) : Function.Injective (List.flatMap f) := by
  intro xs ys eq
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have h := congrArg List.length eq
      simp only [List.flatMap_nil,List.length_nil,List.flatMap_cons,List.length_append,length] at h
      omega
  | cons x xs ih =>
    cases ys with
    | nil =>
      have h := congrArg List.length eq
      simp only [List.flatMap_nil,List.length_nil,List.flatMap_cons,List.length_append,length] at h
      omega
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons] at eq
      obtain ⟨head,tail⟩ := List.append_inj eq ((length x).trans (length y).symm)
      rw [inj head,ih tail]

theorem fields_inj : Function.Injective fields := fixed_inj pack_len (by decide) pack_inj

theorem raw_list_inj : Function.Injective (List.flatMap raw) :=
  fixed_inj raw_len (by decide) raw_inj

theorem fields_length (xs : List Sextic) : (fields xs).length = xs.length * 48 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold fields at *
    rw [List.flatMap_cons,List.length_append,pack_len,ih,List.length_cons,Nat.succ_mul,add_comm]

def block (i : ℕ) (xs : List Sextic) : Input :=
  utf8 "hayate/prs/weight-block/v2" ++ littleEndian 8 i ++
    littleEndian 8 xs.length ++ fields xs

theorem block_inj (i j : ℕ) {xs ys : List Sextic} (eq : block i xs = block j ys) : xs = ys := by
  apply fields_inj
  exact (List.append_inj eq (by simp [List.length_append,TranscriptFrame.littleEndian_length])).2

def header (n : ℕ) :=
  utf8 "hayate/prs/weight-vector/v2" ++ littleEndian 8 6 ++
    littleEndian 8 256 ++ littleEndian 8 n

def chain (state : Digest) (label : Byte) (bytes : Input) :=
  utf8 "hayate/prs/chain/v1" ++ List.ofFn state ++ [label] ++ sized bytes

theorem chain_inj {s t : Digest} {a b : Byte} {x y : Input}
    (eq : chain s a x = chain t b y) : s = t ∧ a = b ∧ x = y := by
  unfold chain at eq
  obtain ⟨ha,hb⟩ := List.append_inj eq (by simp)
  obtain ⟨hc,hd⟩ := List.append_inj ha (by simp)
  unfold sized at hb
  have st := List.ofFn_injective (List.append_cancel_left hc)
  exact ⟨st,(List.singleton_inj.mp hd),
    (List.append_inj hb (by simp [TranscriptFrame.littleEndian_length])).2⟩

end Wire


end
end FormalProof4FHE.HasteBoots.HayateSwitch

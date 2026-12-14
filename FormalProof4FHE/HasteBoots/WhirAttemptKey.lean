module
public import FormalProof4FHE.HasteBoots.WhirRootReader
import all Init.Data.String.Defs

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAttemptKey
open InputIndexedOracle NativeTranscript
open WhirJointQueries (Seed Nonce powInput queryInput seedPhase)
open WhirSharedShake (short long)
open WhirGateWire (tailBytes)
open WhirProofRounds (Queries draw drawn)
open WhirForkExecution (Passed)
open scoped Classical
noncomputable section

def Valid (s : Seed) := s.1.length = 32 ∧ tailBytes 32 s.2.input = s.1

theorem valid (tr : Transcript) (u : World) : Valid (seedPhase tr u).run.1 :=
  ⟨List.length_ofFn,WhirShiftBytes.suffix u tr _ 32⟩

theorem checked {u : World} {log : List Observation} {tr : Transcript}
    {n : Nonce} {g b t : ℕ} {a : Queries} (ok : Passed u log (draw tr n g b t) a) :
    Valid a.seed := by
  rw [(drawn ok).1]
  exact valid _ _

def frame (n : Nonce) :=
  TranscriptFrame.encode ⟨1,utf8 "WHIR PoW nonce v1", NativeUsizeMessage.encode n⟩

theorem positive (n : Nonce) : 0 < (NativeUsizeMessage.encode n).length := by
  unfold NativeUsizeMessage.encode
  split_ifs <;> simp

/-- The nonce header cannot begin inside the eight bytes encoding its label length. -/
theorem align {x y : Input} {n m : Nonce}
    (h : x ++ frame n = y ++ frame m) : y.length ≤ x.length := by
  by_contra! lt
  have len := congrArg List.length h
  simp only [List.length_append,frame,TranscriptFrame.encode_length] at len
  have upper := NativeUsizeMessage.encode_length n
  have lower := positive m
  obtain ⟨j,hj⟩ : ∃ j, y.length - x.length = j+1 := ⟨y.length-x.length-1,by omega⟩
  have small : j < 8 := by omega
  have hit := congrArg (fun z : Input => z[y.length]?) h
  rw [List.getElem?_append_right lt.le,List.getElem?_append_right (le_refl _),hj,
    Nat.sub_self] at hit
  change (TranscriptFrame.littleEndian 8 (utf8 "WHIR PoW nonce v1").length ++ _)[j]? =
    some 1 at hit
  rw [List.getElem?_append_left (by rw [TranscriptFrame.littleEndian_length]; exact small)] at hit
  have no : ∀ i : Fin 8,
      (TranscriptFrame.littleEndian 8 (utf8 "WHIR PoW nonce v1").length)[i.val]? ≠ some 1 := by
    decide +kernel
  exact no ⟨j,small⟩ hit

variable {s r : Seed} {n m : Nonce} {t : ℕ}

theorem query (a : Valid s) (b : Valid r) (eq : queryInput s n t = queryInput r m t) :
    s.1 = r.1 ∧ s.2.input = r.2.input ∧ n = m := by
  unfold queryInput requestInput WhirJointQueries.afterNonce appendBytes absorb at eq
  have h : s.2.input ++ frame n = r.2.input ++ frame m := List.append_cancel_right eq
  have pre := (List.append_inj h (le_antisymm (align h.symm) (align h))).1
  refine ⟨a.2.symm.trans ((congrArg (tailBytes 32) pre).trans b.2),pre,?_⟩
  apply WhirNonceSearch.query_inj s t
  unfold queryInput requestInput WhirJointQueries.afterNonce appendBytes absorb
  rwa [← pre] at eq

theorem pow (a : Valid s) (b : Valid r) (eq : powInput s n = powInput r m) :
    s.1 = r.1 ∧ n = m := by
  unfold powInput at eq
  have pre := (List.append_inj eq (by simp only [List.length_append,a.1,b.1])).1
  refine ⟨List.append_cancel_left pre,WhirNonceSearch.pow_inj s ?_⟩
  unfold powInput
  rwa [← pre] at eq

def Matches (t : ℕ) (xs : Input) (p : Input × Nonce) :=
  ∃ s : Seed, Valid s ∧ s.1 = p.1 ∧ (xs = powInput s p.2 ∨ xs = queryInput s p.2 t)

theorem unique {p q : Input × Nonce} {xs : Input}
    (a : Matches t xs p) (b : Matches t xs q) : p = q := by
  obtain ⟨s,hs,es,h⟩ := a
  obtain ⟨r,hr,er,k⟩ := b
  rcases h with h|h <;> rcases k with k|k
  · obtain ⟨e,f⟩ := pow hs hr (h.symm.trans k)
    exact Prod.ext (es.symm.trans (e.trans er)) f
  · have bad := long r q.2 t
    rw [← k,h,short s hs.1] at bad
    exact (lt_irrefl _ bad).elim
  · have bad := long s p.2 t
    rw [← h,k,short r hr.1] at bad
    exact (lt_irrefl _ bad).elim
  · obtain ⟨e,_,f⟩ := query hs hr (h.symm.trans k)
    exact Prod.ext (es.symm.trans (e.trans er)) f

def decode (t : ℕ) (xs : Input) : Input × Nonce :=
  if h : ∃ p, Matches t xs p then h.choose else ([],0)

theorem decoded {xs : Input} (a : Valid s)
    (h : xs = powInput s n ∨ xs = queryInput s n t) :
    decode t xs = (s.1,n) := by
  have matchKey : Matches t xs (s.1,n) := ⟨s,a,rfl,h⟩
  have existsKey := Exists.intro _ matchKey
  rw [decode,dite_eq_left existsKey]
  exact unique existsKey.choose_spec matchKey

end
end FormalProof4FHE.HasteBoots.WhirAttemptKey

module
public import FormalProof4FHE.HasteBoots.HayateRustRequests
public import FormalProof4FHE.HasteBoots.HayateRustAccess
public import FormalProof4FHE.HasteBoots.HayateCommandRun

@[expose] public section
/-!
# The source trace and the verifier's private record

Recording the reader's queries preserves the cache. The addresses and
tapes in the two roles come from contiguous intervals of that same run.
No input or proof is required to have been produced by a prover.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustArchive

open InputIndexedOracle (Input World)
open HayateArchive (Book book capture result calls ids tapes)
open HayateByteDomain (D left)
open HayateRustAccess (page)
open HayateXofReader (Verifier run old)
open HayateCalls (tape)
open HayateProfiles (Tape)
open HayateDrawPlan (Draw)
open HayateRustRequests (Interval)
open HayateCallList (effective)
open scoped Classical

noncomputable section
set_option maxHeartbeats 1600000

variable {m k off : ℕ} {S : Type} {w : World} {v : Verifier m S} {x : S}
    {ds : List (D m)} {ys zs : List Input} {a b : List Bool}
    {domain : 34 ≤ m} {i : Fin a.length}

theorem cache :
    HayateArchive.cache (book v w x k) = old v w x k := by
  rw [HayateArchive.log]
  funext u
  suffices h : ∀ d, old (capture v) w (x,[]) k u = some d ↔ old v w x k u = some d by
    cases h₁ : old (capture v) w (x,[]) k u with
    | some d => exact ((h d).mp h₁).symm
    | none =>
      cases h₂ : old v w x k u with
      | none => rfl
      | some d => exact False.elim (by have t := (h d).mpr h₂; rw [h₁] at t; cases t)
  intro d
  constructor
  · intro seen
    obtain ⟨hn,rfl,j,lt,t,asked,rfl⟩ := HayateXofReader.no_other _ _ _ _ seen
    change v.ask j (result v w x j).1 = some t at asked
    rw [HayateArchive.value] at asked
    exact (HayateXofReader.available _ _ _ _ ⟨t,hn⟩).mpr ⟨j,lt,asked⟩
  intro seen
  obtain ⟨hn,rfl,j,lt,t,asked,rfl⟩ := HayateXofReader.no_other _ _ _ _ seen
  apply (HayateXofReader.available _ _ _ _ ⟨t,hn⟩).mpr
  refine ⟨j,lt,?_⟩
  change v.ask j (result v w x j).1 = some t
  rwa [HayateArchive.value]

def Split (v : Verifier m S) (w : World) (x : S) (k : ℕ)
    (a b : List Bool) (ys zs : List Input) :=
  (tape v w x k).map (left m) = ys ++ zs ∧ ys.length = a.length ∧ zs.length = b.length

theorem split {ls rs : List Draw} (names : (tape v w x k).map (left m) = effective zs)
    (first : Interval [] ys ls) (second : Interval ys zs rs)
    (main : ls.length = a.length) (key : rs.length = b.length)
    {us : List Input} (sep : effective zs = effective ys ++ us) :
    Split v w x k a b (effective ys) us := by
  have len := first.length
  have len' := second.length
  rw [sep,List.length_append] at len'
  exact ⟨names.trans sep, by simpa [effective,main] using len, by omega⟩

abbrev addresses (r : Book m) (domain : 34 ≤ m) (off : ℕ) (a : List Bool) :=
  List.ofFn (left m ∘ ids r domain off a)

theorem pages (fit : off + a.length ≤ (calls (book v w x k)).length) :
    tapes (book v w x k) domain off a =
      (addresses (book v w x k) domain off a).map (page w) := by
  unfold tapes addresses
  rw [List.map_ofFn]
  refine congrArg List.ofFn (funext fun i => ?_)
  have seen := HayateArchive.queried _ domain off a fit i
  rw [HayateArchive.list] at seen
  simp only [Function.comp_apply]
  rw [HayateArchive.read _ _ _ _ seen,HayateRetries.actual]
  rfl

namespace Split

variable (h : Split v w x k a b ys zs)

include h

theorem length : (tape v w x k).length = a.length+b.length := by
  rw [← List.length_map (f := left m),h.1,List.length_append,h.2.1,h.2.2]

theorem ids_eq (domain : 34 ≤ m) :
    addresses (book v w x k) domain 0 a = ys ∧
    addresses (book v w x k) domain a.length b = zs := by
  let r := book v w x k
  have eq : addresses r domain 0 a ++ addresses r domain a.length b = ys ++ zs := by
    have len : (calls r).length = a.length+b.length := by
      rw [show calls r = tape v w x k from HayateArchive.list ..,h.length]
    have seg := HayateCalls.segments domain a b ((),calls r) len
    exact seg.trans (by
      change (calls (book v w x k)).map (left m) = _
      rw [HayateArchive.list,h.1])
  have len : (addresses r domain 0 a).length = a.length := List.length_ofFn
  have front := congrArg (List.take a.length) eq
  simp only [List.take_append,len,h.2.1,Nat.sub_self,List.take_zero,List.append_nil] at front
  rw [show (addresses r domain 0 a).take a.length = _ from
    List.take_of_length_le len.le,List.take_of_length_le h.2.1.le] at front
  rw [front] at eq
  exact ⟨front,List.append_cancel_left eq⟩

theorem tapes_eq (domain : 34 ≤ m) :
    tapes (book v w x k) domain 0 a = ys.map (page w) ∧
    tapes (book v w x k) domain a.length b = zs.map (page w) := by
  have len : (calls (book v w x k)).length = a.length+b.length := by
    rw [HayateArchive.list,h.length]
  rw [pages (by omega),pages (by omega),(h.ids_eq domain).1,(h.ids_eq domain).2]
  exact ⟨rfl,rfl⟩

end Split

end
end FormalProof4FHE.HasteBoots.HayateRustArchive

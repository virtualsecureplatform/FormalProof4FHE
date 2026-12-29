module
public import FormalProof4FHE.HasteBoots.HayateArchiveRead

@[expose] public section
/-!
# Exceptions and tapes from a private record

The checker can charge a short draw or a reciprocal cancellation
directly from its record. It need not know the length of the
execution after a retry. On an ordinary completion each role
gets exactly its original tapes in order.
-/
namespace FormalProof4FHE.HasteBoots.HayateArchive

open InputIndexedOracle (Input World shake block)
open NativeRootMessage (Digest)
open HayateXofReader (Stream Verifier run old)
open HayateWire (Bounded contents)
open HayateByteDomain (D X left right marked bytes)
open HayateDomains (challenge)
open HayateProfiles (Tape)
open HayateCalls (record tape)
open HayateRetries (raw)
open WhirMultiProof (Cache)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 21000

open HayateRetries (Break Early)
open HayateStops (short stop)
open HayateFramed (adjacent)
open HayateQuantumFold (scalar)
open HayateCalls (names)

variable {n : ℕ} {S : Type} (a b : List Bool) (r : Book n)

def flagged :=
  ∃ x, Early a b (calls r) x ∧
    (short (table r x) ∨ ∃ y ∈ calls r, adjacent (left n y) (left n x) ∧
      stop (scalar (table r y)) (table r x))

theorem mem {x : D n} {l : List (D n)} (h : Early a b l x) : x ∈ l :=
  List.mem_of_getElem? h.choose_spec.2

variable (v : Verifier n S) (w : World) (s : S) (j : ℕ)

theorem fault (h : flagged a b (book v w s j)) :
    Break w a b (tape (capture v) w (s,[]) j) := by
  unfold flagged at h
  rw [list] at h
  rw [same]
  obtain ⟨x,hx,h⟩ := h
  rw [read _ _ _ _ (mem _ _ hx)] at h
  refine ⟨x,hx,?_⟩
  rcases h with left|⟨y,hy,pair,e⟩
  · exact .inl left
  rw [HayateByteReader.previous _ _ pair]
  rwa [read _ _ _ _ hy] at e

variable (domain : 34 ≤ n) (off : ℕ) (l : List Bool)

def ids (i : Fin l.length) := names domain off l ((),calls r) i

def tapes := List.ofFn (table r ∘ ids r domain off l)

theorem queried (fits : off+l.length ≤ (calls r).length) (i : Fin l.length) :
    ids r domain off l i ∈ calls r := by
  have lt : off+i.val < (calls r).length := by omega
  simp [ids,names,List.getElem?_eq_getElem lt]

theorem address (i : Fin l.length) :
    ids (book v w s j) domain off l i =
      names domain off l (result v w s j,tape (capture v) w (s,[]) j) i := by
  simp only [ids,names,list,same]

theorem correct (fits : off+l.length ≤ (calls (book v w s j)).length) :
    tapes (book v w s j) domain off l =
      List.ofFn (raw w ∘ names domain off l (result v w s j,tape (capture v) w (s,[]) j)) := by
  refine congrArg List.ofFn (funext fun i => ?_)
  have h := queried _ domain off l fits i
  rw [list] at h
  dsimp only [Function.comp_apply]
  rw [read v w s j h,address]

end
end FormalProof4FHE.HasteBoots.HayateArchive

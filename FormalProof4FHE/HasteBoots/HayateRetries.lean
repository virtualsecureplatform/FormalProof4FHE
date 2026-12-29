module
public import FormalProof4FHE.HasteBoots.HayateFieldRequest
public import FormalProof4FHE.HasteBoots.HayateCalls

@[expose] public section
/-!
# The first exceptional field draw in the actual call list

A later successful retry can change the length, transcript and
subsequent calls. The first exceptional request within the two
schedules suffices. The suffix of the call list is unrestricted.
-/
namespace FormalProof4FHE.HasteBoots.HayateRetries

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript)
open NativeFieldVector (State)
open HayateFieldRequest (address tape status record)
open HayateProfiles (Tape)
open HayateGoldSix (K basis)
open HayateLookup (Rows rejected)
open HayateByteDomain (D left)
open HayateByteReader (oracle prior previous)
open HayateQuantumFold (scalar)
open HayateTranscriptCheck (interrupted)
open HayateCalls (names)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 23000

variable {n : ℕ} {S : Type} (w : World) (s : Transcript) (label : Input) (l : ℕ)

theorem stable {fuel : ℕ} {r : State} {z : Transcript}
    (e : (record w s label l fuel).1 = .finished r z)
    (k : ℕ) (hk : fuel ≤ k) :
    record w s label l k = record w s label l fuel := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold record at *
  simp only [NativeFieldVector.request_add,e,NativeFieldVector.finished_resume,List.append_nil]
  exact Prod.ext e.symm rfl

theorem equal {fuel : ℕ} {r : State} {z : Transcript}
    (e : (record w s label l fuel).1 = .finished r z)
    (yes : HayateTape.read l (tape w s label l) ≠ none) :
    record w s label l 576 = record w s label l fuel :=
  (HayateFieldRequest.no_retry w s label l (max fuel 576) (le_max_right _ _) yes).symm.trans
    (stable w s label l e _ (le_max_left _ _))

def Returned (x : Input) (y : K) :=
  ∃ (u : Transcript) (a : Input) (fuel : ℕ) (r : State) (z : Transcript)
    (len : r.values.length = 1*6), x = address u a (1*6) ∧
    (record w u a (1*6) fuel).1 = .finished r z ∧
    y = NativeFieldAssembly.assemble basis 1 r.values len 0

def raw (w : World) (i : D n) := HayateJournal.tape (HayateByteCalls.tapes n w) i

theorem actual (d : D n) :
    raw w d = InputIndexedOracle.block w (left n d) 0 (576*8) :=
  HayateLaw.whole (HayateByteDomain.bytes n) w (.inl d)

theorem value {d : D n} {y : K} (h : Returned w (left n d) y)
    (yes : ¬ HayateStops.short (raw w d)) : scalar (raw w d) = y := by
  obtain ⟨u,a,f,r,z,len,eq,e,rfl⟩ := h
  have ht : raw w d = tape w u a (1*6) := by rw [actual,eq]; rfl
  rw [ht] at yes ⊢
  have ok : HayateTape.read (1*6) (tape w u a (1*6)) ≠ none :=
    fun no => yes (HayateStops.shortage (by decide) no)
  have e' : status w u a (1*6) = .finished r z := by rw [status,equal _ _ _ _ e ok,e]
  exact (HayateFieldRequest.scalar w u a e').choose_spec

variable (a b : List Bool) (ds : List (D n))

def Early (x : D n) := ∃ i, i < a.length+b.length ∧ ds[i]? = some x

def Break := ∃ x, Early a b ds x ∧ HayateStops.stop
  (scalar (oracle (left n) (HayateRequests.Reader.blank (raw w) x) (prior (left n x)))) (raw w x)

theorem short {x : D n} (atX : Early a b ds x) (fail : HayateStops.short (raw w x)) :
    Break w a b ds := ⟨x,atX,.inl fail⟩

theorem exhaustion {x : D n} (atX : Early a b ds x) (eq : left n x = address s label l)
    (small : l ≤ 548) {r : State} (no : status w s label l = .suspended r) :
    Break w a b ds := by
  apply short _ _ _ _ atX
  rw [actual,eq]
  exact HayateStops.shortage small ((HayateFieldRequest.suspended _ _ _ _).mpr ⟨_,no⟩)

theorem reciprocal {x y : D n} {u v : K} {d m : ℕ} {T : Rows K m d}
    (first : Early a b ds x) (second : Early a b ds y)
    (pair : HayateFramed.adjacent (left n x) (left n y))
    (one : Returned w (left n x) u) (two : Returned w (left n y) v)
    (cols : d ≤ 2) (legal : ∀ k l, HayateStops.small (T k l)) (hit : rejected T u v) :
    Break w a b ds := by
  by_cases h : HayateStops.short (raw w x)
  · exact short _ _ _ _ first h
  by_cases g : HayateStops.short (raw w y)
  · exact short _ _ _ _ second g
  refine ⟨y,second,?_⟩
  rw [previous _ _ pair,value w one h]
  apply HayateStops.reciprocal (T := T) cols legal
  rw [value w two g]
  exact hit

theorem interruption (domain : 34 ≤ n) (z : S) (h : Break w a b ds) :
    interrupted (names domain 0 a) (raw w) (z,ds) ∨
    interrupted (names domain a.length b) (raw w) (z,ds) := by
  obtain ⟨x,⟨i,lt,atX⟩,h⟩ := h
  by_cases ha : i < a.length
  · refine .inl ⟨⟨i,ha⟩,?_⟩
    simpa only [names,Nat.zero_add,atX,Option.getD_some] using h
  refine .inr ⟨⟨i-a.length,by omega⟩,?_⟩
  simpa only [names,Nat.add_sub_of_le (Nat.le_of_not_lt ha),atX,Option.getD_some] using h

end
end FormalProof4FHE.HasteBoots.HayateRetries

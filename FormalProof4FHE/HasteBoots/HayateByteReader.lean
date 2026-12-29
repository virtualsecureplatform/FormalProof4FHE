module
public import FormalProof4FHE.HasteBoots.HayateFramed
public import FormalProof4FHE.HasteBoots.HayateRequests
public import FormalProof4FHE.HasteBoots.HayateInstructions

@[expose] public section
/-!
# Reading the preceding challenge from the framed request itself

Remove the current frame, skip responses and other non-challenge
frames, and retain the prefix through the most recent effective
request. Its address is distinct from the current one. This
supplies the lookup tuple hash even on an interrupted path.
-/
namespace FormalProof4FHE.HasteBoots.HayateByteReader

open InputIndexedOracle (Input)
open TranscriptFrame (Frame decodeAll encodeMany decodeAll_sound)
open HayateChildren (effective)
open HayateFramed (adjacent)
open HayateProfiles (Tape)
open HayateGoldSix (K)
open HayatePresentation (View)
open HayateScript (Script)
open HayateRequests (Reader)
open HayateInstructions (Request)
open HayateLookup (Rows rejected)
open HayateQuantumFold (scalar)
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 17000

def skip : List Frame → List Frame
  | [] => []
  | t::ts => if effective t then t::ts else skip ts

theorem skip_aux {xs : List Frame} (rest : List Frame) (t : Frame)
    (no : ∀ u ∈ xs, effective u ≠ true) (yes : effective t = true) :
    skip (xs ++ t::rest) = t::rest := by
  induction xs with
  | nil => simp [skip,yes]
  | cons u xs ih =>
    rw [List.cons_append,skip,ite_eq_right (no u List.mem_cons_self)]
    exact ih fun z h => no z (List.mem_cons_of_mem _ h)

def prior (x : Input) :=
  encodeMany (skip ((decodeAll x).getD []).reverse.tail).reverse

theorem address {x y : Input} (p : adjacent x y) : prior y = x ∧ x ≠ y := by
  obtain ⟨xs,ys,a,b,yes,no,hx,hy⟩ := p
  constructor
  · have all : ∀ z ∈ ys.reverse, effective z ≠ true :=
      fun z h => no z (List.mem_reverse.mp h)
    simp only [prior,hy,Option.getD_some,List.reverse_append,List.reverse_singleton,
      List.singleton_append,List.tail_cons]
    rw [skip_aux _ _ all yes,List.reverse_cons,List.reverse_reverse]
    exact (decodeAll_sound _ _ hx).2.symm
  rintro rfl
  have eq := congrArg List.length (Option.some.inj (hx.symm.trans hy))
  simp only [List.length_append,List.length_singleton] at eq
  omega

variable {D V A P : Type} {bs : List Bool} {play : P → Script A bs}
    (code : D ↪ Input) (f : D → Tape)

def oracle (x : Input) : Tape := if h : ∃ i, code i = x then f h.choose else 0

theorem entry (x : D) : oracle code f (code x) = f x := by
  have h : ∃ y, code y = code x := ⟨x,rfl⟩
  rw [oracle,dite_eq_left h,code.injective h.choose_spec]

variable [DecidableEq D]

theorem previous {x y : D} (p : adjacent (code x) (code y)) :
    oracle code (Reader.blank f y) (prior (code y)) = f x := by
  have h : x ≠ y := fun eq => (address p).2 (congrArg code eq)
  rw [(address p).1,entry,Reader.blank,Function.update_of_ne h]

structure Source (D V : Type) (u : View play) where
  bytes : D ↪ Input
  name : V → Fin bs.length → D
  decode : Fin bs.length → (Input → Tape) → Input → Request u.Data

namespace Source
variable {u : View play} (s : Source D V u)

def reader : Reader D V u where
  name := s.name
  prev _ g x := scalar (oracle s.bytes g (prior (s.bytes x)))
  parse i g x := HayateInstructions.run (s.decode i (oracle s.bytes g) (s.bytes x))

theorem shortage {z : V} (i : Fin bs.length) {n : ℕ} (limit : n ≤ 548)
    (fail : HayateTape.read n (f (s.name z i)) = none) :
    s.reader.stopped f z :=
  ⟨i,Or.inl (HayateStops.shortage limit fail)⟩

theorem reciprocal {z : V} {d m : ℕ} {T : Rows K m d}
    (i j : Fin bs.length) (cols : d ≤ 2) (legal : ∀ k l, HayateStops.small (T k l))
    (pair : adjacent (s.bytes (s.name z j)) (s.bytes (s.name z i)))
    (hit : rejected T (scalar (f (s.name z j))) (scalar (f (s.name z i)))) :
    s.reader.stopped f z := by
  refine ⟨i,?_⟩
  change HayateStops.stop (scalar (oracle s.bytes (Reader.blank f (s.name z i))
    (prior (s.bytes (s.name z i))))) (f (s.name z i))
  rw [previous _ _ pair]
  exact HayateStops.reciprocal cols legal hit

end Source
end
end FormalProof4FHE.HasteBoots.HayateByteReader

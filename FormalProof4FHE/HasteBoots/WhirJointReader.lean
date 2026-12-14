module
public import FormalProof4FHE.HasteBoots.WhirFiniteReader

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirJointReader
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirMultiProof (Cache)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output)
open WhirForkExecution (Check)
open WhirContinuation (Trace)
open WhirRepresentative (Geometry empty program final Reached step first second third)
open WhirReaderRisk (Readers Initial Points packet late miss risk)
open WhirDecodedReader (Extension)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {g n m k : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

open WhirPacketMass (weight logs present restore)
open WhirPreludeCases (tape)
open WhirPrefixRisk (Slot pair score localRisk failure reaches)

open WhirFiniteReader (pool slots least total cost cost_eq included)
open WhirPrefixRisk (assemble)

/-- One fixed choice per reachable slot, made before the run. -/
abbrev Plan :=
  ↥(slots z pr pub q fuel init) → ↥(pool z pr pub q fuel init)

def read (f : Plan z pr pub q fuel init) (x : Slot) : Cache :=
  if h : x ∈ slots z pr pub q fuel init then
    final z pr pub q fuel init (tape (f ⟨x,h⟩).val)
  else fun _ => none

def charge (f : Plan z pr pub q fuel init) :=
  ∑ l ∈ (pool z pr pub q fuel init).filter (fun l =>
    tape l ∈ miss z pr pub q fuel init (assemble (read z pr pub q fuel init f))), weight l

theorem exact_charge (f : Plan z pr pub q fuel init) :
    charge z pr pub q fuel init f =
      law (miss z pr pub q fuel init (assemble (read z pr pub q fuel init f))) :=
  (WhirPacketMass.mass _ _ _ _ (WhirReaderRisk.determined z pr pub q fuel init _)).symm

def joint :=
  Finset.univ.inf (charge z pr pub q fuel init)

theorem witness (x : Slot) :
    ∃ l : ↥(pool z pr pub q fuel init),
      cost z pr pub q fuel init x (final z pr pub q fuel init (tape l.val)) ≤
        least z pr pub q fuel init x := by
  have ne : (pool z pr pub q fuel init).Nonempty := ⟨_,present _ _ _ (fun _ => 0)⟩
  obtain ⟨l,hl,optimal⟩ := Finset.exists_min_image _ (fun l =>
    cost z pr pub q fuel init x (final z pr pub q fuel init (tape l))) ne
  exact ⟨⟨l,hl⟩,Finset.le_inf optimal⟩

theorem improves : joint z pr pub q fuel init ≤ total z pr pub q fuel init := by
  choose pick hp using witness z pr pub q fuel init
  let f : Plan z pr pub q fuel init := fun x => pick x.val
  let c := read z pr pub q fuel init f
  have le (x : Slot) :
      law (failure z pr pub q fuel init x (c x)) ≤ least z pr pub q fuel init x := by
    by_cases hx : x ∈ slots z pr pub q fuel init
    · rw [← cost_eq]
      simp only [c,read,dite_eq_left hx]
      exact hp x
    · have no : failure z pr pub q fuel init x (c x) = ∅ := by
        apply Set.eq_empty_of_forall_notMem
        rintro w ⟨a,p,o,tr,ok,key,_⟩
        exact hx (included z pr pub q fuel init x w ⟨a,p,o,tr,ok,key⟩)
      rw [no,measure_empty]
      exact bot_le
  rw [WhirFiniteReader.expansion]
  unfold joint
  refine (Finset.inf_le (Finset.mem_univ f)).trans ?_
  rw [exact_charge]
  exact (measure_mono (WhirPrefixRisk.cover z pr pub q fuel init c)).trans
    ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum le))

theorem attained : ∃ f, charge z pr pub q fuel init f = joint z pr pub q fuel init := by
  have ne : (Finset.univ : Finset (Plan z pr pub q fuel init)).Nonempty := by
    obtain ⟨l,_⟩ := witness z pr pub q fuel init (0,[])
    exact ⟨fun _ => l,Finset.mem_univ _⟩
  obtain ⟨f,_,h⟩ := Finset.exists_min_image _ (charge z pr pub q fuel init) ne
  exact ⟨f,le_antisymm (Finset.le_inf h) (Finset.inf_le (Finset.mem_univ f))⟩

theorem certificate (e : ENNReal) :
    joint z pr pub q fuel init ≤ e ↔ ∃ f, charge z pr pub q fuel init f ≤ e := by
  constructor
  · intro h
    obtain ⟨f,eq⟩ := attained z pr pub q fuel init
    exact ⟨f,eq.le.trans h⟩
  · rintro ⟨f,h⟩
    exact (Finset.inf_le (Finset.mem_univ f)).trans h

theorem bound :
    risk z pr pub q fuel init ≤ law (late z pr pub q fuel init) + joint z pr pub q fuel init := by
  obtain ⟨f,le⟩ := (certificate z pr pub q fuel init _).mp le_rfl
  rw [exact_charge] at le
  exact (WhirReaderRisk.upper z pr pub q fuel init _).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl le))

theorem timing (hq : q ≤ 2^46) :
    risk z pr pub q fuel init ≤ 1 / 2^163 + joint z pr pub q fuel init :=
  (bound z pr pub q fuel init).trans
    (add_le_add (WhirSeedTiming.full32 q z pr pub init fuel hq) le_rfl)

end
end FormalProof4FHE.HasteBoots.WhirJointReader

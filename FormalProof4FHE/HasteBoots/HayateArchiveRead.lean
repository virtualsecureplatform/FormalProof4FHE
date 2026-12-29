module
public import FormalProof4FHE.HasteBoots.HayateArchive

@[expose] public section
/-!
# Exact replies, digest log and finite reads of the recorded run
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

variable {n : ℕ} {S Z : Type} (v : Verifier n S) (w : World) (s : S) (j : ℕ)

theorem returned {x : Input} {t : Tape} (h : lookup (book v w s j) x = some t) :
    t = page (shake w x) ∧
    ∃ i < j, ∃ a, v.ask i (run v w s i) = Option.some a ∧ contents a = x := by
  unfold lookup at h
  obtain ⟨⟨a,b⟩,e,rfl⟩ := Option.map_eq_some_iff.mp h
  have eq := List.find?_some e
  have ha : contents a = x := of_decide_eq_true eq
  subst x
  obtain ⟨rfl,i,lt,eq⟩ := (entry _ _ _ _ a b).mp (List.mem_of_find?_eq_some e)
  exact ⟨rfl,i,lt,a,eq,rfl⟩

theorem found {a : Bounded n} {i : ℕ} (lt : i < j) (e : v.ask i (run v w s i) = some a) :
    lookup (book v w s j) (contents a) = some (page (shake w (contents a))) := by
  cases h : lookup (book v w s j) (contents a) with
  | some t => rw [(returned v w s j h).1]
  | none =>
    have u := (entry v w s j a _).mpr ⟨rfl,i,lt,e⟩
    rw [lookup, Option.map_eq_none_iff,List.find?_eq_none] at h
    exact False.elim (h _ u (by simp))

theorem read {d : D n} (h : d ∈ tape v w s j) : table (book v w s j) d = raw w d := by
  obtain ⟨i,lt,e⟩ := (HayateCalls.contains v w s j d).mp h
  change (lookup _ (contents d.val)).getD 0 = _
  rw [found v w s j lt e,HayateRetries.actual]
  funext k
  simp [block,page,left]; rfl

theorem remembered {x : Input} {d : Digest} (h : cache (book v w s j) x = some d) :
    old (capture v) w (s,[]) j x = some d := by
  by_cases hx : challenge x
  · simp [cache,hx] at h
  rw [cache, ite_eq_right hx] at h
  obtain ⟨t,y,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨rfl,i,lt,a,e,rfl⟩ := returned v w s j y
  have eq : (HayateRandomTape.split (page (shake w (contents a)))).1 =
      block w (contents a) 0 64 := by
    funext k
    rw [HayateRandomTape.leading]
    simp [page,block]
  rw [eq]
  refine (HayateXofReader.available _ _ _ _ ⟨a,hx⟩).mpr ⟨i,lt,?_⟩
  rw [← value v w s i] at e
  exact e

theorem present {x : Input} {d : Digest} (h : old (capture v) w (s,[]) j x = some d) :
    cache (book v w s j) x = some d := by
  obtain ⟨hx,rfl,i,lt,a,e,rfl⟩ := HayateXofReader.no_other _ _ _ _ h
  change v.ask i (result v w s i).1 = some a at e
  rw [value] at e
  rw [cache,ite_eq_right hx,found v w s j lt e,Option.map_some]
  congr 1
  funext k
  rw [HayateRandomTape.leading]
  simp [page,block]

theorem log : cache (book v w s j) = old (capture v) w (s,[]) j := by
  funext x
  cases h : cache (book v w s j) x with
  | some d => exact (remembered _ _ _ _ h).symm
  | none =>
    cases e : old (capture v) w (s,[]) j x with
    | none => rfl
    | some d => exact h.symm.trans (present _ _ _ _ e)

theorem localStep (h : HayateFinitePath.Local v w j (run v w s j)) :
    HayateFinitePath.Local (capture v) w j (result v w s j) := by
  intro x e
  change v.ask j (result v w s j).1 = some x at e
  obtain ⟨k,p⟩ := h x (by rwa [← value v w s j])
  refine ⟨max k (576*8),?_⟩
  intro a ha
  have eq : page a = page (shake w (contents x)) :=
    funext fun t => ha t.val (lt_of_lt_of_le t.isLt (le_max_right _ _))
  rw [value] at e
  simp only [capture,e,save,eq,value,p a (fun i lt => ha i (lt_of_lt_of_le lt (le_max_left _ _)))]

theorem finite (h : HayateFinitePath.Finite v w s j) :
    HayateFinitePath.Finite (capture v) w (s,[]) j :=
  fun i hi => localStep v w s i (h i hi)

end
end FormalProof4FHE.HasteBoots.HayateArchive

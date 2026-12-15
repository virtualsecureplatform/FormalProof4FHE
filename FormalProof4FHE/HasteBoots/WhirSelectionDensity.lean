module
public import FormalProof4FHE.HasteBoots.WhirUnrestricted

@[expose] public section
/-! Exact finite counting tests for every adaptive selector, including
cases where the failure logs overlap or reuse byte coordinates. -/
namespace FormalProof4FHE.HasteBoots.WhirSelectionDensity
open InputIndexedOracle MeasureTheory
open WhirUnrestricted (Logs events legal worst)
open WhirLogSelection (Case seen failure)
open WhirAuxFinish (cell)
open scoped Classical
noncomputable section

variable {s : Set Case} (t : Finset (Logs s))

def coords := t.biUnion fun r => seen r.val

abbrev Values := ↥(coords t) → Byte

def extend (a : Values t) : World := fun c =>
  if h : c ∈ coords t then a ⟨c,h⟩ else 0

def hits := Finset.univ.filter fun a : Values t => extend t a ∈ events s t

def fiber (a : Values t) := assignment (coords t) (extend t a)

theorem determined (a : Values t) (w : World) (hw : w ∈ fiber t a) :
    w ∈ events s t ↔ extend t a ∈ events s t := by
  have eq : ∀ r ∈ t, w ∈ cell r.val ↔ extend t a ∈ cell r.val := by
    intro r hr
    have agree : ∀ c ∈ seen r.val, w c = extend t a c :=
      fun c hc => hw c (Finset.mem_biUnion.mpr ⟨r,hr,hc⟩)
    exact ⟨fun h c hc => (agree c hc).symm.trans (h c hc),
      fun h c hc => (agree c hc).trans (h c hc)⟩
  simp only [events,Set.mem_iUnion,exists_prop]
  exact exists_congr fun r => and_congr_right (eq r)

theorem cover : events s t = ⋃ a ∈ hits t, fiber t a := by
  ext w
  constructor
  · intro h
    let a : Values t := fun c => w c.val
    have hw : w ∈ fiber t a := fun c hc => by simp [extend,hc,a]
    exact Set.mem_iUnion₂.mpr ⟨a,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(determined t a w hw).mp h⟩,hw⟩
  · intro h
    obtain ⟨a,ha,hw⟩ := Set.mem_iUnion₂.mp h
    exact (determined t a w hw).mpr (Finset.mem_filter.mp ha).2

theorem disjoint : Set.PairwiseDisjoint ↑(hits t) (fiber t) := by
  intro a _ b _ ne
  apply Set.disjoint_left.mpr
  intro w ha hb
  apply ne
  funext c
  have eq := (ha c.val c.property).symm.trans (hb c.val c.property)
  simpa [extend,c.property] using eq

theorem mass :
    law (events s t) = (hits t).card / (256 : ENNReal) ^ (coords t).card := by
  rw [cover,measure_biUnion_finset (disjoint t) (fun _ _ => assignment_measurable _ _)]
  simp only [fiber,assignment_mass,Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv,ENNReal.inv_pow]

theorem count (k : ℕ) :
    law (events s t) ≤ 1 / 2^k ↔ (hits t).card * 2^k ≤ 256^(coords t).card := by
  rw [mass,ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
    div_eq_mul_inv,mul_right_comm,← div_eq_mul_inv,
    ENNReal.div_le_iff (by positivity) (by finiteness),one_mul]
  norm_cast

/-- Each assignment is counted once, however many logs it matches. -/
theorem exact_test (s : Set Case) (k : ℕ) :
    (∀ p, legal s p → law (failure p) ≤ 1 / 2^k) ↔
      ∀ u : Finset (Logs s), (hits u).card * 2^k ≤ 256^(coords u).card := by
  rw [WhirUnrestricted.criterion,WhirUnrestricted.finite_sup,iSup_le_iff]
  exact forall_congr' fun u => count u k

theorem violation (k : ℕ) (h : 256^(coords t).card < (hits t).card * 2^k) :
    ∃ p, legal s p ∧ 1 / 2^k < law (failure p) ∧
      ∀ w : World, (OracleProgram.run p (WhirSharedMachine.shared w)).run.2.length ≤
        t.card * 2^47 := by
  have big : 1 / 2^k < law (events s t) :=
    lt_of_not_ge fun bound => h.not_ge ((count t k).mp bound)
  have ne : s.Nonempty := by
    have pos : 0 < law (events s t) := lt_of_le_of_lt bot_le big
    obtain ⟨w,hw⟩ := MeasureTheory.nonempty_of_measure_ne_zero pos.ne'
    obtain ⟨r,_,_⟩ := Set.mem_iUnion₂.mp hw
    obtain ⟨c,hc,_⟩ := r.property
    exact ⟨c,hc⟩
  obtain ⟨p,ok,sub,cost⟩ := WhirUnrestricted.finite_cover ne t
  exact ⟨p,ok,big.trans_le (measure_mono sub),cost⟩

end
end FormalProof4FHE.HasteBoots.WhirSelectionDensity

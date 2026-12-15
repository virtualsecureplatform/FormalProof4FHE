module
public import FormalProof4FHE.HasteBoots.WhirAdaptiveSearch
public import FormalProof4FHE.HasteBoots.WhirMerkleCache
public import FormalProof4FHE.HasteBoots.WhirMachinePrefixes

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirAdaptiveInputs
open InputIndexedOracle NativeTranscript ObservationReplay MeasureTheory
open WhirSharedMachine (shared view)
open WhirLogSelection (Trace Case seen chosen record)
open WhirPreludeCases (logs)
open WhirMerkleCache (keys keyOf)
open OracleProgram (Program run)
open WhirSelectionBits (box weight box_mass)
open WhirAdaptiveSearch (Test charged success)
open WhirMachinePrefixes (powPass)
open scoped Classical
noncomputable section

theorem touched (l : Trace) (x : Input) (i : ℕ) (m : .inl (x,i) ∈ seen l) :
    x ∈ keys l := by
  obtain ⟨a,ha,h⟩ := Finset.mem_biUnion.mp m
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  refine List.mem_filterMap.mpr ⟨o,ho,?_⟩
  cases o with
  | start => simp [view,coordinates] at h
  | output y j d | hash y d =>
    obtain ⟨u,hu,eq⟩ := Finset.mem_image.mp h
    have pos := Nat.zero_lt_of_lt (Finset.mem_range.mp hu)
    simp only [Sum.inl.injEq,Prod.mk.injEq] at eq
    simp [keyOf,pos,eq.1]

variable (p : Program Input)

def inputs (l : Trace) := insert (chosen p l) (keys l).toFinset

def Budget (q : ℕ) := ∀ l ∈ logs (record p), (inputs p l).card ≤ q

theorem from_length (q : ℕ) (len : ∀ l ∈ logs (record p), l.length ≤ q) :
    Budget p (q+1) := by
  intro l hl
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  exact (List.toFinset_card_le _).trans ((List.length_filterMap_le _ _).trans (len l hl))

theorem charged_subset (test : Input → Test)
    (locality : ∀ x, ∀ c ∈ (test x).coords, ∃ i, c = .inl (x,i))
    (l : Trace) : charged p (fun x => {x}) test l ⊆ inputs p l := by
  intro x hx
  rcases (Finset.mem_filter.mp hx).2 with sel | read
  · exact Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp sel))
  obtain ⟨c,mc,mt⟩ := Finset.not_disjoint_iff.mp read
  obtain ⟨i,rfl⟩ := locality x c mt
  exact Finset.mem_insert.mpr (.inr (List.mem_toFinset.mpr (touched l x i mc)))

theorem search (test : Input → Test)
    (locality : ∀ x, ∀ c ∈ (test x).coords, ∃ i, c = .inl (x,i))
    (q : ℕ) (cost : Budget p q) (rate : ENNReal) (bound : ∀ x, law (test x).hit ≤ rate) :
    law {w | w ∈ (test (run p (shared w)).run.1).hit} ≤ q * rate := by
  have eq : {w | w ∈ (test (run p (shared w)).run.1).hit} =
      success p (fun x => {x}) test := by ext; simp [success]
  rw [eq]
  apply WhirAdaptiveSearch.budget _ _ _ q rate _ bound
  intro l hl
  exact (Finset.card_le_card (charged_subset p test locality l)).trans (cost l hl)

def powTest (cut : ℕ) (x : Input) : Test where
  coords := {.inl (x,0),.inl (x,1),.inl (x,2)}
  allowed c := if c = .inl (x,2) then Finset.univ.filter fun b : Byte => b.val < cut else {0}

theorem pow_hit (cut : ℕ) (x : Input) (w : World) :
    w ∈ (powTest cut x).hit ↔ powPass cut (sha512 (shared w) x) := by
  rw [WhirSharedMachine.digest]
  simp [Test.hit,powTest,box,powPass,block,shake]

theorem pow_mass (cut : ℕ) (x : Input) (hc : cut ≤ 256) :
    law (powTest cut x).hit = cut * (256 : ENNReal)⁻¹ ^ 3 := by
  have card : (Finset.univ.filter fun b : Byte => b.val < cut).card = cut := by
    let f : Fin cut → Byte := fun b => b.castLE hc
    have eq : (Finset.univ.filter fun b : Byte => b.val < cut) = Finset.univ.image f := by
      ext b
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
      exact ⟨fun h => ⟨⟨b.val,h⟩,Fin.ext rfl⟩,
        fun ⟨a,e⟩ => by subst b; exact a.isLt⟩
    rw [eq,Finset.card_image_of_injective _ (show Function.Injective f from
      fun _ _ e => Fin.ext (congrArg (fun b : Byte => b.val) e)),Finset.card_univ,Fintype.card_fin]
  rw [Test.hit,box_mass]
  simp [powTest,weight,card]
  ring

def passes (cut : ℕ) : Set World :=
  {w | powPass cut (sha512 (shared w) (run p (shared w)).run.1)}

theorem pow_local (cut : ℕ) : ∀ x, ∀ c ∈ (powTest cut x).coords, ∃ i, c = .inl (x,i) := by
  intro x c h
  simp only [powTest,Finset.mem_insert,Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨_,rfl⟩

theorem adaptive_pow (q : ℕ) (cost : Budget p q) (cut : ℕ) (hc : cut ≤ 256) :
    law (passes p cut) ≤ q * (cut * (256 : ENNReal)⁻¹ ^ 3) := by
  simpa only [pow_hit,passes] using
    search p (powTest cut) (pow_local cut) q cost _ (fun x => (pow_mass cut x hc).le)

theorem calibrated (q : ℕ) (cost : Budget p q) :
    law (passes p 64) ≤ q / 2^18 ∧ law (passes p 128) ≤ q / 2^17 := by
  constructor
  · refine (adaptive_pow p q cost 64 (by decide)).trans_eq ?_
    rw [div_eq_mul_inv]
    congr 1
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  · refine (adaptive_pow p q cost 128 (by decide)).trans_eq ?_
    rw [div_eq_mul_inv]
    congr 1
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num

variable {n : ℕ}

def blockTest (x : Input) (off : ℕ) (needle : Fin n → Byte) : Test where
  coords := Finset.univ.image fun i : Fin n => .inl (x,off + i.val)
  allowed c := Finset.univ.filter fun b =>
    ∀ i : Fin n, c = .inl (x,off + i.val) → b = needle i

theorem block_hit (x : Input) (off : ℕ) (needle : Fin n → Byte) (w : World) :
    w ∈ (blockTest x off needle).hit ↔ block w x off n = needle := by
  constructor
  · intro h
    funext i
    exact (Finset.mem_filter.mp (h _ (Finset.mem_image.mpr
      ⟨i,Finset.mem_univ _,rfl⟩))).2 i rfl
  · intro h c _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    rintro i rfl
    exact congrFun h i

abbrev Segment (n : ℕ) := Input × ℕ × (Fin n → Byte)

def segmentTest (s : Segment n) := blockTest s.1 s.2.1 s.2.2

/-- If the offset or target itself depends on replies, each reachable
alternative touching a read coordinate counts towards the budget. -/
theorem adaptive_match (choose : Program (Segment n)) (q : ℕ)
    (cost : ∀ l ∈ logs (record choose),
      (charged choose (fun s => {s}) segmentTest l).card ≤ q) :
    law {w | let s := (run choose (shared w)).run.1
             block w s.1 s.2.1 n = s.2.2} ≤ q * (256 : ENNReal)⁻¹ ^ n := by
  have mass (s : Segment n) : law (segmentTest s).hit ≤ (256 : ENNReal)⁻¹ ^ n := by
    have eq : (segmentTest s).hit = {w | block w s.1 s.2.1 n = s.2.2} :=
      Set.ext (block_hit s.1 _ _)
    rw [eq,WhirSelectionProfile.block_mass]
  simpa only [success,Finset.mem_singleton,exists_eq_left,segmentTest,block_hit] using
    WhirAdaptiveSearch.budget choose (fun s => {s}) segmentTest q _ cost mass

variable (off : Input → ℕ) (needle : Input → Fin n → Byte) (base : Program Case)
  (exceptional : Input → Program Case)

def override := OracleProgram.bind p fun x =>
  WhirSelectionProfile.overrideOn base x (off x) (needle x) (exceptional x)

def trigger (x : Input) := blockTest x (off x) (needle x)

theorem trigger_local : ∀ x, ∀ c ∈ (trigger off needle x).coords, ∃ i, c = .inl (x,i) := by
  intro x c mc
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mc
  exact ⟨_,rfl⟩

theorem trigger_mass (x : Input) :
    law (trigger off needle x).hit = (256 : ENNReal)⁻¹ ^ n := by
  have eq : (trigger off needle x).hit = {w | block w x (off x) n = needle x} :=
    Set.ext (block_hit x _ _)
  rw [eq,WhirSelectionProfile.block_mass]

theorem override_event :
    law (WhirLogSelection.failure (override p off needle base exceptional)) ≤
      law (WhirLogSelection.failure base) +
        law {w | w ∈ (trigger off needle (run p (shared w)).run.1).hit} := by
  apply WhirSelectionProfile.fallback
  intro w outside
  let x := (run p (shared w)).run.1
  have no : bytes (shared w) x (off x) n ≠ List.ofFn (needle x) :=
    fun eq => outside ((block_hit x _ _ w).mpr (List.ofFn_injective eq))
  rw [override,OracleProgram.run_bind]
  change (run (if bytes (shared w) x (off x) n = List.ofFn (needle x)
    then exceptional x else base) (shared w)).run.1 = _
  rw [ite_eq_right no]

theorem override_bound (q : ℕ) (cost : Budget p q) :
    law (WhirLogSelection.failure (override p off needle base exceptional)) ≤
      law (WhirLogSelection.failure base) + q * (256 : ENNReal)⁻¹ ^ n := by
  exact (override_event p off needle base exceptional).trans
    (add_le_add le_rfl (search p _ (trigger_local off needle) q cost _
      (fun x => (trigger_mass off needle x).le)))

end
end FormalProof4FHE.HasteBoots.WhirAdaptiveInputs

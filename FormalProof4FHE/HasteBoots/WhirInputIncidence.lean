module
public import FormalProof4FHE.HasteBoots.WhirSharpDegree

@[expose] public section
/-! For small switch budgets, it suffices to count cases whose accepting
logs read the same input. No search over background replies is needed. -/
namespace FormalProof4FHE.HasteBoots.WhirInputIncidence
open InputIndexedOracle MeasureTheory
open WhirLogSelection (Case seen)
open WhirPreludeCases (logs tape)
open WhirSharpDegree (uniform feasible)
open WhirInputDegree (within conflict coords)
open WhirCompactSelection (charge)
open WhirInputSwitch (key)
open scoped Classical
noncomputable section

def uses (x : Input) (c : Case) :=
  ∃ r ∈ logs (c.withMode true).verifier, ∃ j : ℕ, .inl (x,j) ∈ seen r

theorem used {x : Input} {v : World} {c : Case} (h : conflict x v c) : uses x c := by
  obtain ⟨r,m,j,hit,_⟩ := h
  exact ⟨r,m,j,hit⟩

/-- Choose one byte absent from the at most 255 witness positions.
A constant response then conflicts with all the cases at once. -/
theorem simultaneous (s : Finset Case) (x : Input) (small : s.card < 256)
    (all : ∀ c ∈ s, uses x c) :
    ∃ v : World, ∀ c ∈ s, conflict x v c := by
  choose r m j hit using fun c : ↥s => all c.val c.property
  let f : ↥s → Byte := fun c => tape (r c) (.inl (x,j c))
  have gap : (Finset.univ.image f).card < (Finset.univ : Finset Byte).card := by
    refine Finset.card_image_le.trans_lt ?_
    simpa [Byte] using small
  obtain ⟨b,_,fresh⟩ := Finset.exists_mem_notMem_of_card_lt_card gap
  refine ⟨fun _ => b,?_⟩
  intro c hc
  let i : ↥s := ⟨c,hc⟩
  exact ⟨r i,m i,j i,hit i,fun eq =>
    fresh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq.symm⟩)⟩

variable (domain : Set Case) (price : Case → ℕ) (d : ℕ)

def cap :=
  ∀ s : Finset Case, ↑s ⊆ domain → ∀ x, (∀ c ∈ s, uses x c) → ∑ c ∈ s, price c ≤ d

theorem sufficient (h : cap domain price d) :
    uniform domain (fun s => ∑ c ∈ s, price c ≤ d) :=
  WhirSharpDegree.sufficient _ _ fun s hs x _ all => h s hs x fun c m => used (all c m)

/-- A violation either already uses fewer than 256 positive charges,
or any 255 of them suffice to violate the bound. -/
theorem exact_cap {floor : ℕ} (large : ∀ c ∈ domain, price c ≠ 0 → floor ≤ price c)
    (small : d < 255 * floor) :
    uniform domain (fun s => ∑ c ∈ s, price c ≤ d) ↔ cap domain price d := by
  refine ⟨fun h s hs x all => ?_,sufficient domain price d⟩
  have test := WhirSharpDegree.necessary domain (fun t => ∑ c ∈ t, price c ≤ d)
    (by simp) (WhirSharpDegree.restrict _ _ h)
  let t := s.filter fun c => price c ≠ 0
  have sub : t ⊆ s := Finset.filter_subset _ _
  have check (u : Finset Case) (hu : u ⊆ t) (sz : u.card < 256) :
      ∑ c ∈ u, price c ≤ d := by
    obtain ⟨v,ok⟩ := simultaneous u x sz fun c m => all c (sub (hu m))
    exact test u (fun _ m => hs (sub (hu m))) x v ok
  by_cases few : t.card < 256
  · have eq : ∑ c ∈ t, price c = ∑ c ∈ s, price c := by
      apply Finset.sum_subset sub
      intro c m no
      exact by_contra fun pos => no (Finset.mem_filter.mpr ⟨m,pos⟩)
    rw [← eq]
    exact check t (Finset.Subset.refl _) few
  · obtain ⟨u,hu,sz⟩ := Finset.exists_subset_card_eq (show 255 ≤ t.card by omega)
    have lower : ∑ _c ∈ u, floor ≤ ∑ c ∈ u, price c :=
      Finset.sum_le_sum fun c m => large c (hs (sub (hu m))) (Finset.mem_filter.mp (hu m)).2
    rw [Finset.sum_const,smul_eq_mul,sz] at lower
    exact (small.not_ge (lower.trans (check u hu (by omega)))).elim

theorem exact_degree (small : d < 255) :
    uniform domain (fun s => s.card ≤ d) ↔
      ∀ s : Finset Case, ↑s ⊆ domain → ∀ x, (∀ c ∈ s, uses x c) → s.card ≤ d := by
  simpa only [cap,Finset.sum_const,smul_eq_mul,mul_one] using
    exact_cap domain (fun _ => 1) d (floor := 1) (fun _ _ _ => le_rfl) small

theorem charge_floor (c : Case) (ne : charge c ≠ 0) : 227 ≤ charge c := by
  unfold charge WhirGuardPrice.units at *
  split_ifs at * <;> omega

theorem exact_fee (small : d < 255 * 227) :
    uniform domain (fun s => ∑ c ∈ s, charge c ≤ d) ↔ cap domain charge d :=
  exact_cap _ _ _ (fun c _ => charge_floor c) small

def load (s : Finset Case) (x : Input) := ∑ c ∈ s.filter (uses x), price c

def peak (s : Finset Case) := ((coords s).image key).sup (load price s)

theorem finite (s : Finset Case) : cap ↑s price d ↔ peak price s ≤ d := by
  constructor
  · intro h
    apply Finset.sup_le
    intro x _
    exact h _ (Finset.filter_subset _ _) x fun _ m => (Finset.mem_filter.mp m).2
  · intro h t sub x all
    rcases t.eq_empty_or_nonempty with empty|ne
    · simp [empty]
    obtain ⟨c,m⟩ := ne
    obtain ⟨r,hr,j,hit⟩ := all c m
    have mem : x ∈ (coords s).image key := Finset.mem_image.mpr
      ⟨.inl (x,j),Finset.mem_biUnion.mpr ⟨c,sub m,Finset.mem_biUnion.mpr ⟨r,hr,hit⟩⟩,rfl⟩
    have inc : t ⊆ s.filter (uses x) := fun a ma => Finset.mem_filter.mpr ⟨sub ma,all a ma⟩
    exact (Finset.sum_le_sum_of_subset inc).trans ((Finset.le_sup (f := load price s) mem).trans h)

theorem sharp (s : Finset Case) (small : d < 255 * 227) :
    uniform ↑s (fun t => ∑ c ∈ t, charge c ≤ d) ↔ peak charge s ≤ d :=
  (exact_fee _ _ small).trans (finite _ _ _)

variable {S : Type} (select : S → OracleMachine.Command S Case) (init : S) (s : Finset Case)

theorem caps (ok : within select init ↑s) :
    WhirSwitchWork.Caps select init (s.sup charge) (peak charge s) := by
  have localFee := sufficient ↑s charge (peak charge s) ((finite _ _ _).mpr le_rfl)
  intro q l hl
  have sub : WhirSwitchWork.picked select init q l ⊆ s := fun c m =>
    ok q c (Finset.mem_biUnion.mpr ⟨l,hl,m⟩)
  refine ⟨?_,localFee S select init ok q l hl⟩
  unfold WhirSwitchWork.base WhirSwitchWork.picked
  unfold WhirSwitchWork.picked at sub
  cases h : WhirLogSelection.chosen (WhirLifetimeSearch.prefixAt select init q) l with
  | inl => simp [WhirLifetimeSearch.nominate]
  | inr c =>
    rw [h] at sub
    simp only [WhirLifetimeSearch.nominate,Finset.sum_singleton]
    exact Finset.le_sup (f := charge) (sub (Finset.mem_singleton_self c))

theorem work (ok : within select init ↑s) :
    law (WhirForcedLifetime.uncertified select init) * 2^92 ≤
      ((s.sup charge : ℕ) : ENNReal) + (∫⁻ w, WhirSwitchWork.reads select init w ∂law) * peak charge s :=
  WhirSwitchWork.work _ _ (caps select init s ok)

theorem risk (ok : within select init ↑s)
    (budget : ((s.sup charge : ℕ) : ENNReal) +
      (∫⁻ w, WhirSwitchWork.reads select init w ∂law) * peak charge s ≤ 4096) :
    law (WhirForcedLifetime.uncertified select init) ≤ 1 / 2^80 :=
  WhirSwitchWork.calibrated _ _ (caps select init s ok) budget

end
end FormalProof4FHE.HasteBoots.WhirInputIncidence

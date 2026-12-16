module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamRouting

@[expose] public section
/-! Bound every request left open by a guarded observation, charging widths separately by profile. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamMenus
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestStreamProfile (Profile profile window size)
open WhirHonestStreamDesign (Request audit)
open WhirHonestStreamRouting (program room budgeted)
open WhirHonestStreamPrice (cap)
open WhirHonestWidePrice (ceiling)
open WhirHonestStreamCache (keys)
open WhirHonestNonceScope (Guarded)
open WhirHonestAdaptivePlan (value result)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirLifetimeSearch (path member)
open WhirLogSelection (record chosen)
open WhirPreludeCases (logs)
open scoped Classical
noncomputable section

def rate (r : Profile) (n : ℕ) : ENNReal :=
  if n ≤ 2^29 then 1 / 2^81
  else if n ≤ 2^47 then 3 / 2^81
  else if room n ≤ 2^128 then WhirHonestWideOpening.price r.pow18 (room n) (window r.n) r.n
  else 1

variable {X : Type} (p : Program X)

def streams := (logs (record p)).sup fun l => (keys l).card

theorem perProfile (guard : Guarded p) (route : X → Request) (r : Profile) :
    law {w | profile (route (value p w)).table.design.c = r ∧
      w ∈ event (program p route) incorrect} ≤ rate r (streams p) := by
  have bound (q : ℕ) (le : room (streams p) ≤ q) (h : q ≤ 2^128) :
      law {w | profile (route (value p w)).table.design.c = r ∧
        w ∈ event (program p route) incorrect} ≤
          WhirHonestWideOpening.price r.pow18 q (window r.n) r.n := by
    refine (measure_mono ?_).trans (budgeted p route r _ q le h)
    rintro w ⟨eq,hit⟩
    exact ⟨⟨guard _,Finset.le_sup (f := fun l => (keys l).card) (member p w),eq⟩,hit⟩
  unfold rate
  split
  · exact (bound cap (by unfold room cap; omega) (by decide)).trans
      (WhirHonestStreamPrice.full _ _ _ (size _))
  split
  · exact (bound ceiling (by unfold room cap ceiling; omega) (by decide)).trans
      ((le_add_right le_rfl).trans (WhirHonestWidePrice.precise _ _ _ (size _)))
  split
  · exact bound _ le_rfl (by assumption)
  · exact prob_le_one

variable (menu : X → Finset Request)

def group (r : Profile) (x : X) :=
  (menu x).filter fun a => profile a.table.design.c = r

def width (r : Profile) :=
  (logs (record p)).sup fun l => (group menu r (chosen p l)).card

def profiles := (logs (record p)).biUnion fun l =>
  (menu (chosen p l)).image fun a => profile a.table.design.c

def bad (r : Profile) : Set World :=
  {w | ∃ a ∈ group menu r (value p w), w ∈ event (audit a) incorrect}

private def pick (fallback : Request) (r : Profile) (i : ℕ) (x : X) : Request :=
  let s := group menu r x
  if h : i < s.card then (s.equivFin.symm ⟨i,h⟩).val else fallback

private theorem replay (fallback : Request) (r : Profile) (w : World)
    (a : Request) (ha : a ∈ group menu r (value p w)) :
    ∃ i : Fin (width p menu r), pick menu fallback r i.val (value p w) = a := by
  let s := group menu r (value p w)
  let y : s := ⟨a,ha⟩
  let i := s.equivFin y
  have h := Finset.le_sup (f := fun l => (group menu r (chosen p l)).card) (member p w)
  rw [WhirLifetimeSearch.value] at h
  refine ⟨⟨i.val,i.isLt.trans_le h⟩,?_⟩
  change (if h : i.val < s.card then (s.equivFin.symm ⟨i.val,h⟩).val else fallback) = a
  rw [dite_eq_left i.isLt]
  exact congrArg Subtype.val (s.equivFin.symm_apply_apply y)

variable (e : Request → Set World) (charge : Profile → ENNReal)

def groupEvent (r : Profile) : Set World :=
  {w | ∃ a ∈ group menu r (value p w), w ∈ e a}

private theorem groupBound (r : Profile)
    (bound : ∀ f : X → Request, law {w | profile (f (value p w)).table.design.c = r ∧
      w ∈ e (f (value p w))} ≤ charge r) :
    law (groupEvent p menu e r) ≤ width p menu r * charge r := by
  rcases Set.eq_empty_or_nonempty (groupEvent p menu e r) with empty|⟨_,a,_⟩
  · rw [empty,measure_empty]
    exact zero_le
  let f := fun i : Fin (width p menu r) => pick menu a r i.val
  let branch := fun i => {w | profile (f i (value p w)).table.design.c = r ∧
    w ∈ e (f i (value p w))}
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le Finset.univ branch).trans ?_)
  · rintro w ⟨b,hb,hit⟩
    obtain ⟨i,eq⟩ := replay p menu a r w b hb
    change f i (value p w) = b at eq
    refine Set.mem_iUnion₂.mpr ⟨i,Finset.mem_univ _,?_⟩
    unfold branch
    simp only [Set.mem_ofPred_eq,eq]
    exact ⟨(Finset.mem_filter.mp hb).2,hit⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound (f i))

theorem aggregate (bound : ∀ r : Profile, ∀ f : X → Request,
    law {w | profile (f (value p w)).table.design.c = r ∧ w ∈ e (f (value p w))} ≤ charge r) :
    law {w | ∃ a ∈ menu (value p w), w ∈ e a} ≤
      ∑ r ∈ profiles p menu, width p menu r * charge r := by
  refine (measure_mono ?_).trans ((measure_biUnion_finset_le (profiles p menu)
    (groupEvent p menu e)).trans
      (Finset.sum_le_sum fun r _ => groupBound p menu e charge r (bound r)))
  rintro w ⟨a,ha,hit⟩
  refine Set.mem_iUnion₂.mpr ⟨profile a.table.design.c,?_,a,Finset.mem_filter.mpr ⟨ha,rfl⟩,hit⟩
  refine Finset.mem_biUnion.mpr ⟨_,member p w,Finset.mem_image.mpr ⟨a,?_,rfl⟩⟩
  rw [WhirLifetimeSearch.value]
  exact ha

private theorem atProfile (guard : Guarded p) (r : Profile) (f : X → Request) :
    law {w | profile (f (value p w)).table.design.c = r ∧
      w ∈ event (audit (f (value p w))) incorrect} ≤ rate r (streams p) := by
  refine (measure_mono ?_).trans (perProfile p guard f r)
  rintro w ⟨eq,y,hit,no⟩
  refine ⟨eq,y,?_,no⟩
  change value (program p f) w = some y
  rw [program,result]
  exact hit

theorem groupRisk (guard : Guarded p) (r : Profile) :
    law (bad p menu r) ≤ width p menu r * rate r (streams p) :=
  groupBound p menu (fun a => event (audit a) incorrect) (fun t => rate t (streams p))
    r (atProfile p guard r)

def risk := ∑ r ∈ profiles p menu, width p menu r * rate r (streams p)

theorem simultaneous (guard : Guarded p) :
    law {w | ∃ a ∈ menu (value p w), w ∈ event (audit a) incorrect} ≤ risk p menu :=
  aggregate p menu (fun a => event (audit a) incorrect) (fun t => rate t (streams p))
    (atProfile p guard)

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamMenus

module
public import FormalProof4FHE.HasteBoots.WhirHonestViewRisk
import all FormalProof4FHE.HasteBoots.WhirHonestViewRank

@[expose] public section
/-! Count configurations reached on the event of interest at each guarded observation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestLiveMenu
open InputIndexedOracle NativeTranscript
open OracleProgram (Program)
open WhirGroundQueries (answer)
open WhirLogSelection (record chosen)
open WhirLifetimeSearch (member value)
open WhirPreludeCases (logs)
open WhirHonestNonceScope (Guarded)
open WhirHonestViewOptions (options possible agree)
open WhirHonestViewScan (view exactView)
open WhirHonestViewRank (decode)
open scoped Classical
noncomputable section

variable {X Y : Type} (p : Program X) (s : Set World) (probe : Program Y)

def menu (y : Y) :=
  ((logs (record p)).image (chosen p)).filter
    (fun a => ∃ v ∈ s, answer probe v = y ∧ answer p v = a)

theorem possibleAt (y : Y) (a : X) :
    a ∈ menu p s probe y ↔ ∃ v ∈ s, answer probe v = y ∧ answer p v = a := by
  rw [menu,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  obtain ⟨v,_,_,rfl⟩ := h
  exact Finset.mem_image.mpr ⟨_,member p v,value p v⟩

def width (w : World) := (menu p s probe (answer probe w)).card

def peak := sSup (Set.range (width p s probe))

theorem below (w : World) : width p s probe w ≤ peak p s probe := by
  have bd : BddAbove (Set.range (width p s probe)) := by
    refine ⟨((logs (record p)).image (chosen p)).card,?_⟩
    rintro _ ⟨v,rfl⟩
    exact Finset.card_le_card (Finset.filter_subset _ _)
  exact le_csSup bd (Set.mem_range_self w)

theorem peak_le (M : ℕ) (h : ∀ w, width p s probe w ≤ M) : peak p s probe ≤ M := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨w,rfl⟩
  exact h w

def pick (i : ℕ) (y : Y) := decode p i (menu p s probe y)

theorem index (w : World) (hw : w ∈ s) :
    ∃ i < width p s probe w, pick p s probe i (answer probe w) = answer p w := by
  let t := menu p s probe (answer probe w)
  let a : t := ⟨answer p w,(possibleAt p s probe _ _).mpr ⟨w,hw,rfl,rfl⟩⟩
  refine ⟨(t.equivFin a).val,(t.equivFin a).isLt,?_⟩
  change decode p (t.equivFin a).val t = _
  rw [decode,dite_eq_left (t.equivFin a).isLt]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply a)

theorem exactSize (M : ℕ) : peak p s probe ≤ M ↔
    ∃ f : Fin M → Y → X, ∀ w ∈ s, ∃ i, f i (answer probe w) = answer p w := by
  constructor
  · intro h
    refine ⟨fun i => pick p s probe i.val,?_⟩
    intro w hw
    obtain ⟨i,lt,eq⟩ := index p s probe w hw
    exact ⟨⟨i,lt.trans_le ((below p s probe w).trans h)⟩,eq⟩
  · rintro ⟨f,cover⟩
    apply peak_le
    intro w
    have sub : menu p s probe (answer probe w) ⊆
        Finset.univ.image (fun i => f i (answer probe w)) := by
      intro a ha
      obtain ⟨v,hv,eq,rfl⟩ := (possibleAt p s probe _ _).mp ha
      obtain ⟨i,hit⟩ := cover v hv
      rw [eq] at hit
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,hit⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by simp))

theorem single : peak p s probe ≤ 1 ↔
    ∀ w ∈ s, ∀ v ∈ s, answer probe w = answer probe v → answer p w = answer p v := by
  constructor
  · intro h w hw v hv eq
    exact Finset.card_le_one.mp ((below p s probe w).trans h) _
      ((possibleAt p s probe _ _).mpr ⟨w,hw,rfl,rfl⟩) _
      ((possibleAt p s probe _ _).mpr ⟨v,hv,eq.symm,rfl⟩)
  · intro eq
    apply peak_le
    intro w
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨v,hv,ev,rfl⟩ := (possibleAt p s probe _ _).mp ha
    obtain ⟨u,hu,eu,rfl⟩ := (possibleAt p s probe _ _).mp hb
    exact eq v hv u hu (ev.trans eu.symm)

theorem subset (w : World) : menu p s (view p) (answer (view p) w) ⊆ options p w := by
  intro a ha
  obtain ⟨v,_,eq,rfl⟩ := (possibleAt p s (view p) _ _).mp ha
  rw [(exactView p v).1,(exactView p w).1] at eq
  rw [← eq]
  exact WhirHonestViewOptions.contains p v

theorem noLarger : peak p s (view p) ≤ WhirHonestViewRank.peak p := by
  apply peak_le
  intro w
  exact (Finset.card_le_card (subset p s w)).trans (WhirHonestViewRank.below p w)

variable (flag : Program (Option X))
    (exactFlag : ∀ v a, answer flag v = some a ↔ v ∈ s ∧ answer p v = a)
include exactFlag

theorem compatible (w : World) (a : X) :
    a ∈ menu p s (view flag) (answer (view flag) w) ↔
      ∃ v ∈ s, agree w v ∧ answer p v = a := by
  rw [possibleAt]
  constructor
  · rintro ⟨v,hv,eq,rfl⟩
    rw [(exactView flag v).1,(exactView flag w).1] at eq
    have hit : some (answer p v) ∈ options flag w := by
      rw [← eq,possible]
      exact ⟨v,fun _ _ _ => rfl,(exactFlag v _).mpr ⟨hv,rfl⟩⟩
    obtain ⟨u,hu,yes⟩ := (possible flag w _).mp hit
    obtain ⟨mem,ans⟩ := (exactFlag u _).mp yes
    exact ⟨u,mem,hu,ans⟩
  · rintro ⟨v,hv,eq,rfl⟩
    exact ⟨v,hv,(WhirHonestViewRank.same (view flag) w v eq
      (WhirHonestViewScan.guarded flag (WhirSharedMachine.shared w))).symm,rfl⟩

theorem optimal {ι : Type} [Fintype ι] (code : ι → Program Y)
    (f : ι → Y → X) (guard : ∀ i, Guarded (code i))
    (cover : ∀ v ∈ s, ∃ i, f i (answer (code i) v) = answer p v) :
    peak p s (view flag) ≤ Fintype.card ι := by
  apply peak_le
  intro w
  have sub : menu p s (view flag) (answer (view flag) w) ⊆
      Finset.univ.image (fun i => f i (answer (code i) w)) := by
    intro a ha
    obtain ⟨v,hv,eq,rfl⟩ := (compatible p s flag exactFlag w a).mp ha
    obtain ⟨i,hit⟩ := cover v hv
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(congrArg (f i)
      (WhirHonestViewRank.same (code i) w v eq (guard i (WhirSharedMachine.shared w)))).trans hit⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))

theorem minimal (guard : Guarded probe) : peak p s (view flag) ≤ peak p s probe := by
  obtain ⟨f,cover⟩ := (exactSize p s probe _).mp le_rfl
  simpa only [Fintype.card_fin] using
    optimal p s flag exactFlag (fun _ => probe) f (fun _ => guard) cover

end
end FormalProof4FHE.HasteBoots.WhirHonestLiveMenu

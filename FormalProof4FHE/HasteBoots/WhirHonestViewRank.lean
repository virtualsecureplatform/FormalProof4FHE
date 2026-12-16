module
public import FormalProof4FHE.HasteBoots.WhirHonestViewScan

@[expose] public section
/-! The exact number of alternatives any family of guarded selectors must cover. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestViewRank
open InputIndexedOracle NativeTranscript
open OracleProgram (Program run)
open WhirSharedMachine (shared)
open WhirHonestLocalScope (allowed clean)
open WhirHonestNonceScope (Guarded)
open WhirHonestViewOptions (options agree possible contains)
open WhirHonestViewScan (view exactView)
open WhirGroundQueries (answer)
open WhirLifetimeSearch (path)
open scoped Classical
noncomputable section

variable {X : Type} (p : Program X)

def decode (i : ℕ) (t : Finset X) :=
  if h : i < t.card then (t.equivFin.symm ⟨i,h⟩).val else answer p (fun _ => 0)

theorem index (w : World) :
    ∃ i < (options p w).card, decode p i (answer (view p) w) = answer p w := by
  rw [(exactView p w).1]
  let t := options p w
  let a : t := ⟨answer p w,contains p w⟩
  refine ⟨(t.equivFin a).val,(t.equivFin a).isLt,?_⟩
  change decode p (t.equivFin a).val t = _
  rw [decode,dite_eq_left (t.equivFin a).isLt]
  exact congrArg Subtype.val (t.equivFin.symm_apply_apply a)

private theorem same (w v : World) (h : agree w v) (ok : clean p w) :
    answer p w = answer p v := by
  unfold answer
  unfold clean path at ok
  induction p with
  | pure => rfl
  | start x tail ih =>
    rw [run,ObservationReplay.run_bind] at ok
    rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    exact ih (fun o ho => ok o (List.mem_append_right _ ho))
  | read x off n k ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have hx : allowed x := ok (.output x off (bytes (shared w) x off n))
      (List.mem_append_left _ (List.mem_singleton_self _))
    have eq : bytes (shared w) x off n = bytes (shared v) x off n :=
      congrArg List.ofFn (funext fun i : Fin n => h x hx (off + i.val))
    rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    change answer (k (bytes (shared w) x off n)) w = answer (k (bytes (shared v) x off n)) v
    rw [← eq]
    exact ih _ (fun o ho => ok o (List.mem_append_right _ ho))
  | hash x k ih =>
    rw [run,ObservationReplay.run_bind] at ok
    have hx : allowed x := ok (.hash x (List.ofFn (sha512 (shared w) x)))
      (List.mem_append_left _ (List.mem_singleton_self _))
    have eq : sha512 (shared w) x = sha512 (shared v) x :=
      funext fun i => h x hx (0 + i.val)
    rw [run,run,ObservationReplay.run_bind,ObservationReplay.run_bind]
    change answer (k (sha512 (shared w) x)) w = answer (k (sha512 (shared v) x)) v
    rw [← eq]
    exact ih _ (fun o ho => ok o (List.mem_append_right _ ho))

theorem necessary {ι Y : Type} [Fintype ι] (code : ι → Program Y)
    (pick : ι → Y → X) (guard : ∀ i, Guarded (code i))
    (cover : ∀ v, ∃ i, pick i (answer (code i) v) = answer p v) (w : World) :
    (options p w).card ≤ Fintype.card ι := by
  let f := fun i => pick i (answer (code i) w)
  have sub : options p w ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨v,h,rfl⟩ := (possible p w a).mp ha
    obtain ⟨i,hit⟩ := cover v
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,(congrArg (pick i)
      (same (code i) w v h (guard i (shared w)))).trans hit⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))

theorem exactSize (M : ℕ) :
    (∀ w, (options p w).card ≤ M) ↔
      ∃ (code : Fin M → Program (Finset X)) (pick : Fin M → Finset X → X),
        (∀ i, Guarded (code i)) ∧ (∀ w, ∃ i, pick i (answer (code i) w) = answer p w) := by
  constructor
  · intro h
    refine ⟨fun _ => view p,fun i => decode p i.val,
      fun _ => WhirHonestViewScan.guarded p,?_⟩
    intro w
    obtain ⟨i,lt,eq⟩ := index p w
    exact ⟨⟨i,lt.trans_le (h w)⟩,eq⟩
  · rintro ⟨code,pick,guard,cover⟩ w
    simpa only [Fintype.card_fin] using necessary p code pick guard cover w

theorem treeLimit (w : World) :
    (options p w).card ≤ (WhirHonestBranchTree.tree p).size := by
  let t := WhirHonestBranchTree.tree p
  have cover (v : World) : ∃ i : Fin t.size, answer (t.code i.val) v = answer p v := by
    obtain ⟨i,lt,eq,_⟩ := t.replay v
    exact ⟨⟨i,lt⟩,eq⟩
  simpa only [Fintype.card_fin] using necessary p (fun i : Fin t.size => t.code i.val)
    (fun _ => id) (fun i => t.safe i.val) cover w

theorem factor {B : Type} [Fintype B] (w : World) (f : B → X)
    (h : ∀ v, agree w v → ∃ i, f i = answer p v) :
    (options p w).card ≤ Fintype.card B := by
  have sub : options p w ⊆ Finset.univ.image f := by
    intro a ha
    obtain ⟨v,ok,rfl⟩ := (possible p w a).mp ha
    obtain ⟨i,eq⟩ := h v ok
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,eq⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ]))

def peak := sSup (Set.range (fun w => (options p w).card))

theorem below (w : World) : (options p w).card ≤ peak p := by
  have bd : BddAbove (Set.range (fun v => (options p v).card)) := by
    refine ⟨(WhirHonestBranchTree.tree p).size,?_⟩
    rintro _ ⟨v,rfl⟩
    exact treeLimit p v
  exact le_csSup bd (Set.mem_range_self w)

theorem peak_le (M : ℕ) (ok : ∀ w, (options p w).card ≤ M) : peak p ≤ M := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨v,rfl⟩
  exact ok v

theorem single : peak p ≤ 1 ↔ ∀ w v, agree w v → answer p w = answer p v := by
  constructor
  · intro le w v eq
    exact Finset.card_le_one.mp ((below p w).trans le) _ (contains p w)
      _ ((possible p w _).mpr ⟨v,eq,rfl⟩)
  · intro eq
    apply peak_le
    intro w
    have sub : options p w ⊆ {answer p w} := by
      intro a ha
      obtain ⟨v,h,rfl⟩ := (possible p w a).mp ha
      exact Finset.mem_singleton.mpr (eq w v h).symm
    exact (Finset.card_le_card sub).trans (by simp)

end
end FormalProof4FHE.HasteBoots.WhirHonestViewRank

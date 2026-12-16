module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamEntryMenu
import all FormalProof4FHE.HasteBoots.WhirHonestStreamEntryMenu
import all FormalProof4FHE.HasteBoots.WhirHonestStreamSeparated

@[expose] public section
/-! Rank the accepting entries and headers separately at each first digest. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamEntryWidth
open InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestGateTable (Checked inputs)
open WhirHonestQueryInputs (fixed plans space)
open WhirHonestFourRoots (Roots)
open WhirHonestCommitPlan (Fields)
open WhirHonestLayout (Layout)
open WhirHonestStreamAdvice (Advice)
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
noncomputable section

open MeasureTheory
open WhirHonestStreamEntries
open WhirHonestStreamEntryReplay (request localize)
open WhirHonestStreamHeaders (roots)
open WhirHonestStreamRouting (program)
open WhirHonestStreamHeaderRisk (failure)
open WhirHonestStreamVerdict (loss risk)
open WhirHonestSelectedVerifier (incorrect)
open WhirAcceptTransfer (event)
open WhirLogSelection (chosen record)
open WhirPreludeCases (logs)
open scoped Classical

variable {X : Type} (p : Program X) (s : Schema) (a : Advice) (l : Layout)
    (i : Bool) (r : X → Digest → Entry s) (g : X → Roots → Fields s.c.index s.c.k)

def route (x : X) := request s (r x) a l (g x) i

def entries (d : Digest) :=
  ((logs (record p)).filter fun t => ∃ w, chosen p t = value p w ∧
    value (first s a l) w = d ∧ value (program p (route s a l i r g)) w ≠ none).image
      fun t => r (chosen p t) d

def headers (e : Entry s) (rs : Roots) :=
  ((logs (record p)).filter fun t => ∃ w, chosen p t = value p w ∧
    roots (route s a l i r g (value p w)) w = rs ∧ r (value p w) (rs 0) = e ∧
    value (program p (route s a l i r g)) w ≠ none).image fun t => g (chosen p t) rs

def depth (d : Digest) (e : Entry s) :=
  Finset.univ.sup fun rs : Roots =>
    if rs 0 = d then (headers p s a l i r g e rs).card else 0

def slots (d : Digest) := (entries p s a l i r g d).sigma fun e =>
  Finset.range (depth p s a l i r g d e)

def width := Finset.univ.sup fun d => (slots p s a l i r g d).card

private theorem member_le {A : Type} [Fintype A] (f : A → ℕ) (x : A) :
    f x ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ x)

theorem charge (d : Digest) :
    (slots p s a l i r g d).card =
      ∑ e ∈ entries p s a l i r g d, depth p s a l i r g d e := by
  simp only [slots,Finset.card_sigma,Finset.card_range]

def atRank {A : Type} (b : Finset A) (fallback : A) (j : ℕ) : A :=
  if h : j < b.card then (b.equivFin.symm ⟨j,h⟩).val else fallback

private theorem find {A : Type} (b : Finset A) (fallback x : A) (mem : x ∈ b) :
    ∃ j < b.card, atRank b fallback j = x := by
  let y : b := ⟨x,mem⟩
  let j := b.equivFin y
  refine ⟨j.val,j.isLt,?_⟩
  rw [atRank,dite_eq_left j.isLt]
  exact congrArg Subtype.val (b.equivFin.symm_apply_apply y)

def slot (j : ℕ) (d : Digest) :=
  atRank (slots p s a l i r g d) ⟨r (value p (fun _ => 0)) d,0⟩ j

def field (j : ℕ) (rs : Roots) :=
  let y := slot p s a l i r g j (rs 0)
  atRank (headers p s a l i r g y.1 rs) (g (value p (fun _ => 0)) rs) y.2

def fixedRequest (j : ℕ) := request s (fun d => (slot p s a l i r g j d).1) a l
  (field p s a l i r g j) i

theorem cover (w : World) (u : Fixed)
    (hit : value (program p (route s a l i r g)) w = some u) :
    ∃ j : Fin (width p s a l i r g), value (audit (fixedRequest p s a l i r g j.val)) w = some u := by
  let x := value p w
  let b := route s a l i r g x
  let rs := roots b w
  let d := rs 0
  let e := r x d
  have hd : d = value (first s a l) w :=
    WhirHonestStreamEntryMenu.rowZero s (r x) a l (g x) i w
  have ok := Option.ne_none_iff_exists'.mpr ⟨u,hit⟩
  have he : e ∈ entries p s a l i r g d :=
    Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨WhirLifetimeSearch.member p w,
      w,WhirLifetimeSearch.value p w,hd.symm,ok⟩,
      congrArg (fun z => r z d) (WhirLifetimeSearch.value p w)⟩
  have hh : g x rs ∈ headers p s a l i r g e rs :=
    Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨WhirLifetimeSearch.member p w,
      w,WhirLifetimeSearch.value p w,rfl,rfl,ok⟩,
      congrArg (fun z => g z rs) (WhirLifetimeSearch.value p w)⟩
  obtain ⟨n,hn,readHeader⟩ := find _ (g (value p (fun _ => 0)) rs) _ hh
  have le : (headers p s a l i r g e rs).card ≤ depth p s a l i r g d e := by
    have h := member_le (fun z : Roots =>
      if z 0 = d then (headers p s a l i r g e z).card else 0) rs
    rw [ite_eq_left (show rs 0 = d from rfl)] at h
    exact h
  have mem : ⟨e,n⟩ ∈ slots p s a l i r g d :=
    Finset.mem_sigma.mpr ⟨he,Finset.mem_range.mpr (hn.trans_le le)⟩
  obtain ⟨j,hj,readSlot⟩ := find _ ⟨r (value p (fun _ => 0)) d,0⟩ _ mem
  have hw : (slots p s a l i r g d).card ≤ width p s a l i r g :=
    member_le (fun z => (slots p s a l i r g z).card) d
  refine ⟨⟨j,hj.trans_le hw⟩,?_⟩
  have hslot : slot p s a l i r g j d = ⟨e,n⟩ := readSlot
  have hfield : field p s a l i r g j rs = g x rs := by
    unfold field
    rw [hslot]
    exact readHeader
  have hentry : r x (value (first s a l) w) =
      (slot p s a l i r g j (value (first s a l) w)).1 := by
    rw [← hd,hslot]
  rw [program,result] at hit
  exact ((WhirHonestStreamHeaders.localize b (field p s a l i r g j) w hfield.symm).trans
    (localize a l w s (r x) (fun z => (slot p s a l i r g j z).1)
      (field p s a l i r g j) i hentry)).symm.trans hit

theorem transfer (bad : Fixed → World → Prop) (ε : ENNReal)
    (bound : ∀ b, law (failure bad (audit b)) ≤ ε) :
    law (failure bad (program p (route s a l i r g))) ≤ width p s a l i r g * ε := by
  let eventAt := fun j : Fin (width p s a l i r g) =>
    failure bad (audit (fixedRequest p s a l i r g j.val))
  refine (measure_mono ?_).trans ((measure_iUnion_le eventAt).trans ?_)
  · rintro w ⟨u,h,no⟩
    obtain ⟨j,hj⟩ := cover p s a l i r g w u h
    exact Set.mem_iUnion.mpr ⟨j,u,hj,no⟩
  rw [tsum_fintype]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun j : Fin (width p s a l i r g) => fun _ =>
      bound (fixedRequest p s a l i r g j.val))

theorem statement :
    law (loss (program p (route s a l i r g))) ≤ width p s a l i r g * (1 / 2^78) :=
  transfer p s a l i r g (fun u w => w ∈ WhirStatement.violation (compiled u)) _ risk

theorem output :
    law (event (program p (route s a l i r g)) incorrect) ≤ width p s a l i r g * (1 / 2^81) :=
  transfer p s a l i r g (fun u _ => incorrect u) _ WhirHonestStreamSeparated.wrong

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamEntryWidth

module
public import FormalProof4FHE.HasteBoots.WhirHonestStreamKeys

@[expose] public section
/-! Cover successful selections by fixed header functions indexed separately at each realized root tuple. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestStreamAlternatives
open InputIndexedOracle NativeTranscript MeasureTheory
open OracleProgram (Program)
open WhirHonestAdaptivePlan (value result)
open WhirHonestStreamDesign (Request audit)
open WhirHonestFourRoots (Roots)
open WhirHonestStreamHeaders (Header roots replace)
open WhirHonestGateTable (Checked inputs)
open WhirHonestLayoutCodes (code Code shared)
open WhirHonestStreamAdvice (Advice)
open WhirHonestLayout (Layout)
open WhirGoldFour (K)
open scoped Classical
noncomputable section
open WhirHonestStreamKeys (key Key fields representative)
open WhirHonestStreamRouting (program)
open WhirLogSelection (chosen record)
open WhirPreludeCases (logs)
open WhirLifetimeSearch (member)
open WhirFixedAssignment (Fixed)

variable {X : Type} (p : Program X) (route : X → Request)

def requests := (logs (record p)).image fun l => route (chosen p l)

def keys := (requests p route).image key

theorem memberRequest (w : World) : route (value p w) ∈ requests p route :=
  Finset.mem_image.mpr ⟨_,member p w,congrArg route (WhirLifetimeSearch.value p w)⟩

variable (k : Key)

def anchor := if h : ∃ b ∈ requests p route, key b = k then h.choose
  else route (value p (fun _ => 0))

theorem anchorKey (hk : k ∈ keys p route) : key (anchor p route k) = k := by
  have h := Finset.mem_image.mp hk
  rw [anchor,dite_eq_left h]
  exact h.choose_spec.2

def bucket := (requests p route).filter fun b => key b = k

def live (rs : Roots) := (bucket p route k).filter fun b =>
  ∃ w, route (value p w) = b ∧ roots (anchor p route k) w = rs ∧
    value (program p route) w ≠ none

def headers (rs : Roots) :=
  (live p route k rs).image fun b => fields (anchor p route k) b rs

def width := Finset.univ.sup fun rs => (headers p route k rs).card

def count := ∑ j ∈ keys p route, width p route j

def choose (i : ℕ) (rs : Roots) : Header (anchor p route k).table :=
  let s := headers p route k rs
  if h : i < s.card then (s.equivFin.symm ⟨i,h⟩).val else (anchor p route k).fields rs

def request (i : ℕ) := replace (anchor p route k) (choose p route k i)

private theorem member_le {A : Type} [Fintype A] (f : A → ℕ) (x : A) :
    f x ≤ Finset.univ.sup f := Finset.le_sup (f := f) (Finset.mem_univ x)

private theorem onRoots (rs : Roots) :
    (headers p route k rs).card ≤ width p route k := by
  unfold width
  exact member_le (fun t => (headers p route k t).card) rs

theorem cover (w : World) (f : Fixed) (hit : value (program p route) w = some f) :
    ∃ j ∈ keys p route, ∃ i : Fin (width p route j),
      value (audit (request p route j i.val)) w = some f := by
  let b := route (value p w)
  let j := key b
  have hb : b ∈ requests p route := memberRequest p route w
  have hj : j ∈ keys p route := Finset.mem_image.mpr ⟨b,hb,rfl⟩
  let r := anchor p route j
  let rs := roots r w
  let s := headers p route j rs
  have mem : b ∈ live p route j rs := Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨hb,rfl⟩,w,rfl,rfl,Option.ne_none_iff_exists'.mpr ⟨f,hit⟩⟩
  let a : s := ⟨fields r b rs,Finset.mem_image.mpr ⟨b,mem,rfl⟩⟩
  let i := s.equivFin a
  have bound : s.card ≤ width p route j := onRoots p route j rs
  refine ⟨j,hj,⟨i.val,i.isLt.trans_le bound⟩,?_⟩
  have h : fields r b rs = choose p route j i.val rs := by
    unfold choose
    dsimp only
    rw [dite_eq_left i.isLt]
    exact (congrArg Subtype.val (s.equivFin.symm_apply_apply a)).symm
  rw [program,result] at hit
  exact (representative r b (anchorKey p route j hj).symm w (choose p route j i.val) h).symm.trans hit

theorem capped : width p route k ≤ (bucket p route k).card :=
  Finset.sup_le fun _ _ => Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

theorem total : count p route ≤ (requests p route).card := by
  refine (Finset.sum_le_sum (s := keys p route) fun j _ => capped p route j).trans_eq ?_
  exact Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by
    unfold keys
    rw [Finset.filter_eq_self.mpr (fun b hb => Finset.mem_image_of_mem key hb)])

end
end FormalProof4FHE.HasteBoots.WhirHonestStreamAlternatives

import FormalProof4FHE.LWE.GSWOneCircularDigitProbeSecurity

/-! # Accounting for adaptive queries using a graph of product columns -/

open scoped BigOperators Classical FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule
open OracleComp Matrix Filter
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit
open NativeSparse (Tree Random)
open DigitSlice (Observers Noises Secure maskAt)
open IntervalBits (out)
open NativeFixedBody (patch)
open StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted (levelRow)
open GSWQuadraticPreimageGSW
open NativeHints (address address_pair address_public address_body)
open NativeBlock (Price)
open IntervalCover.Circuit.Gates.Decode (queryPoly)
open StoredParity.Circuit.Correction.Worst.Padding.Mini.Remix (atRoot)
open DigitSlice (Flat face Relevant Needed ActiveBudget coefficient residual)
open DigitOwner (AtRow table)
open DigitStream (Machine Run visit finish nextState simulate send sendRight leftState
  columns changeMask localColumn)
open NativeLibrary (Free Sparse first library first_free first_gate gateBound gate_bound)
open DigitProbe (Link Private PrivateCoins Interior)
open Extrapolate (score)
open Sketch (accept)
open Switch.Slice.Partial.Graph.Gates.Unread (Entries rows heavy)

/-! ## Logging adaptive visits without changing the column interface -/

section

variable {T C U : Type} (D : Machine C U T) (keep : List C → Bool)

/-- The whole query history is stored on the querying side. The final
test can reject the run using any predicate on this history. -/
def logVisits : Machine C U (T × List C) where
  start := (D.start,[])
  ask := fun z ↦ D.ask z.1
  update := fun z u ↦ (D.update z.1 u,z.2 ++ (D.ask z.1).toList)
  value := fun z ↦ if keep z.2 then D.value z.1 else 0
  unit := by
    intro z
    split
    · exact D.unit _
    · norm_num

theorem log_link {c : C} {a b : ℕ} (h : Link D c a b) :
    Link (logVisits D keep) c a b := by
  obtain ⟨req,rep,g,hg⟩ := h
  refine ⟨fun z ↦ req z.1,rep,fun z y ↦ (g z.1 y,z.2 ++ (D.ask z.1).toList),?_⟩
  intro z u hu
  exact Prod.ext (hg z.1 u hu) rfl

theorem log_run {A : C → U} {s : T} {L : List C} {r : ℝ}
    (h : Run D A s L r) (P : List C) :
    Run (logVisits D keep) A (s,P) L (if keep (P ++ L) then r else 0) := by
  induction h generalizing P with
  | stop hs =>
    rw [List.append_nil]
    exact .stop hs
  | @read s c L r hs _ ih =>
    refine .read hs ?_
    simpa only [logVisits,hs,Option.toList_some,List.append_assoc,List.singleton_append]
      using ih (P ++ [c])

theorem log_initial {A : C → U} {s : T} {L : List C} {r : ℝ}
    (h : Run D A s L r) :
    Run (logVisits D keep) A (s,[]) L (if keep L then r else 0) :=
  log_run D keep h []

end

/-! ## Paying for only the product queries on a path -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "Pos" => Fin (dimension k)
local notation "Col" => Fin (count k)
local notation "Cells" => Finset (Fin (dimension k))
local notation "Wg" => TFHE.Gadget.Base.Parameters.levels (native k)
local notation "Level" => Fin Wg

local notation "Edge" => Triangle.Index (dimension k)
local notation "Graph" => Finset (Triangle.Index (dimension k))
local notation "CList" => List (Fin (count k))

variable (r : Fin (count k) → ℕ) (m : ℕ)

def tag (c : Col) : Option (Edge) :=
  match address k c with
  | some (i,j,_) => if h : i ≠ j then some (Triangle.slot i j h) else none
  | none => none

def charge (L : CList) (c : Col) : ℕ :=
  if (tag k c).isSome then List.count c L * r c else 0

def bill (L : CList) : ℕ := ∑ c, charge k r L c

def costly (L : CList) : Finset (Col) := Finset.univ.filter fun c ↦ m < charge k r L c

def busy (L : CList) : Graph :=
  Finset.univ.filter fun u ↦ some u ∈ (costly k r m L).image (tag k)

theorem count_busy (L : CList) :
    (busy k r m L).card * (m+1) ≤ bill k r L := by
  have h : (busy k r m L).card ≤ (costly k r m L).card := by
    refine le_trans ?_ (Finset.card_image_le (s := costly k r m L) (f := tag k))
    exact Finset.card_le_card_of_injOn some (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ he ↦ Option.some.inj he)
  refine (Nat.mul_le_mul_right (m+1) h).trans ?_
  rw [← smul_eq_mul,← Finset.sum_const]
  refine le_trans (Finset.sum_le_sum fun c hc ↦
    show m+1 ≤ charge k r L c from (Finset.mem_filter.mp hc).2) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ ↦ Nat.zero_le _)

theorem sparse (L : CList) {d : ℕ}
    (h : 2 * bill k r L * d.choose 2 ≤ Nat.choose N 2 * (m+1)) :
    Sparse d (busy k r m L) := by
  unfold Sparse
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
  rw [Nat.mul_right_comm, Nat.mul_assoc 2 _ (m+1)]
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 (count_busy k r m L))).trans h

theorem tag_at (i j : Pos) (h : i ≠ j) (d : Level) :
    tag k (levelRow k (i,j.succ) d) = some (Triangle.slot i j h) := by
  simp [tag,address_pair,h]

theorem away (T : Cells) (i j : Pos) (hi : i ∈ T) (hj : j ∈ T) (h : i ≠ j)
    (L : CList) (hf : Free T (busy k r m L)) (d : Level) :
    L.count (levelRow k (i,j.succ) d) * r (levelRow k (i,j.succ) d) ≤ m := by
  let c : Col := levelRow k (i,j.succ) d
  let u := Triangle.slot i j h
  have he : tag k c = some u := tag_at k i j h d
  refine le_of_not_gt fun ht ↦ ?_
  have hc : c ∈ costly k r m L := by
    rw [costly,Finset.mem_filter]
    exact ⟨Finset.mem_univ _,by simpa [charge,he] using (show m < L.count c * r c from ht)⟩
  have hu : u ∈ busy k r m L :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_image.mpr ⟨c,hc,he⟩⟩
  have hp := hf u hu
  unfold u Triangle.slot at hp
  rw [Half.pair_rank] at hp
  rcases lt_or_gt_of_ne h with h'|h'
  · simp [min_eq_left h'.le,max_eq_right h'.le,hi,hj] at hp
  · simp [min_eq_right h'.le,max_eq_left h'.le,hi,hj] at hp

end

end FormalProof4FHE.LWE.GSWOneCircular.DigitSchedule

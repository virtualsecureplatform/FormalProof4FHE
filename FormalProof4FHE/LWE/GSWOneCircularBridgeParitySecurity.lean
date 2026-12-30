import FormalProof4FHE.LWE.GSWOneCircularBridgeParityList

/-! # Prediction of one parity between groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.BridgeParity
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open ActiveSet (Full)
open IntervalCover (noise)
open DigitSlice (Observers)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux index)
open IntervalTriangle (Table)

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

open SingleHint (hidden)

open VertexPad (Tests Admissible)

open VertexGroups (group known)

/-! ## Complementing one reference group preserves exactly the recorded data -/

section
variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "Joint" => Bits (aux k) → Table k → ProbComp Bool

variable {u v : ℕ} (e : Fin u ⊕ Fin v ≃ Fin (aux k)) (p : Fin v → Fin u) (i j : Fin u)
local notation "links" => (fun a ↦ some (p a))
local notation "sides" h:arg => VertexGroups.record k e (fun a ↦ some (p a)) h

def toggle (h : Ks) : Ks := group k e links (sides h)
  (VertexGroups.mask (fun r ↦ decide (r = i)) (pins k e h))

theorem same (h : Ks) : sides (toggle k e p i h) = sides h :=
  known k e links _ _

theorem twice : Function.Involutive (toggle k e p i) := by
  intro h
  apply (images k e p _ _).mp
  refine ⟨(same k e p i _).trans (same k e p i h),?_⟩
  funext r
  simp [pins,toggle,reference,VertexGroups.mask]

theorem opposite (hij : i ≠ j) (h : Ks) :
    mark k e i j (toggle k e p i h) = !(mark k e i j h) := by
  simp [mark,toggle,reference,VertexGroups.mask,pins,Ne.symm hij]

theorem balanced (hij : i ≠ j) :
    VertexQuery.Balanced k (mark k e i j) (menu k e p i j hij) := by
  let σ := (twice k e p i).toPerm _
  exact ⟨σ,fun h ↦ ⟨(exact_record k e p i j hij _ _).mpr (same k e p i h),
    opposite k e p i j hij h⟩⟩

theorem depends (hij : i ≠ j) :
    VertexQuery.Depends k e links (menu k e p i j hij) :=
  fun h z ↦ (exact_record k e p i j hij h z).mpr

theorem readers (hij : i ≠ j) (D : Joint) :
    VertexQuery.only k (menu k e p i j hij) D ↔ ∀ h z, sides h = sides z → D h = D z := by
  simp only [VertexQuery.only,exact_record]

end

/-! ## Predicting the bridge between any two groups with the other references hidden -/

section
local notation "cost" u:arg => (fun k ↦ 2^(u k - 2))
local notation "regular" => OuterLWE.Secure index aux
local notation "Frame" k:arg u:arg v:arg => Fin u ⊕ Fin v ≃ Fin (aux k)

def Model (u : ℕ → ℕ) (b : VertexQuery.BitsAt) (A : VertexQuery.Menus (cost u)) :=
  ∀ᶠ k in atTop, ∃ (v : ℕ) (e : Frame k (u k) v) (p : Fin v → Fin (u k))
      (i j : Fin (u k)) (h : i ≠ j),
    b k = mark k e i j ∧ A k = menu k e p i j h

variable {u : ℕ → ℕ} {b : VertexQuery.BitsAt} {A : VertexQuery.Menus (cost u)}

theorem exact (hm : Model u b A) : VertexQuery.Exact b A := by
  filter_upwards [hm] with k hk
  obtain ⟨_,e,p,i,j,h,hb,hA⟩ := hk
  rw [hb,hA]
  exact lists k e p i j h

theorem groups (hm : Model u b A) : VertexQuery.Groups b A u := by
  filter_upwards [hm] with k hk
  obtain ⟨v,e,p,i,j,h,hb,hA⟩ := hk
  rw [hb,hA]
  exact ⟨balanced k e p i j h,v,e,_,depends k e p i j h⟩

theorem near (hl : OuterLWE.Secure index u) (hm : Model u b A) (P : Polynomial ℕ)
    (D : Tests) (hd : Admissible P D) (hs : VertexQuery.Sees A D) :
    negligible (fun k ↦ ENNReal.ofReal |VertexQuery.success k (b k) (D k) - 1/2|) :=
  VertexQuery.near b A hl (groups hm) P D hd hs

theorem full_iff (hl : regular) (hm : Model u b A)
    (a : ℕ) (h : ∀ᶠ k in atTop, u k - 2 ≤ PrecisionBudget.span k * a) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → VertexQuery.Compiled b A F := by
  obtain ⟨Q,hq⟩ := RelativeHint.short (u := fun k ↦ u k - 2) a h
  exact VertexQuery.full_iff b A hl Q hq (exact hm)

theorem family (hl : regular) (hm : Model u b A)
    (a : ℕ) (h : ∀ᶠ k in atTop, u k - 2 ≤ PrecisionBudget.span k * a)
    (hp : VertexQuery.Private b A) : Operational.Reusable noise ∧ Full := by
  obtain ⟨Q,hq⟩ := RelativeHint.short (u := fun k ↦ u k - 2) a h
  exact VertexQuery.family b A hl Q hq (exact hm) hp

theorem two (hl : regular) {A : VertexQuery.Menus (cost (fun _ : ℕ ↦ 2))}
    (hm : Model (fun _ ↦ 2) b A) :
    Full ↔ ∀ (P : Polynomial ℕ) (F : Observers), Small F P → VertexQuery.Compiled b A F :=
  full_iff (u := fun _ ↦ 2) hl hm 0 (Eventually.of_forall fun _ ↦ Nat.zero_le _)

def predicate (u : ℕ → ℕ) : VertexQuery.BitsAt := fun k ↦
  if h : 2 ≤ u k ∧ u k ≤ aux k then
    mark k (BlockLWE.coords h.2) ⟨0,by omega⟩ ⟨1,by omega⟩ else fun _ ↦ false

noncomputable def standard (u : ℕ → ℕ)
    (p : ∀ k, 2 ≤ u k → Fin (aux k - u k) → Fin (u k)) : VertexQuery.Menus (cost u) :=
  fun k ↦ if h : 2 ≤ u k ∧ u k ≤ aux k then
    menu k (BlockLWE.coords h.2) (p k h.1) ⟨0,by omega⟩ ⟨1,by omega⟩
      (by intro he; have := congrArg Fin.val he; simp at this)
    else fun _ _ _ ↦ false

theorem placement (p : ∀ k, 2 ≤ u k → Fin (aux k - u k) → Fin (u k))
    (hu : ∀ᶠ k in atTop, 2 ≤ u k ∧ u k ≤ aux k) :
    Model u (predicate u) (standard u p) := by
  filter_upwards [hu] with k h
  refine ⟨_,BlockLWE.coords h.2,p k h.1,⟨0,by omega⟩,⟨1,by omega⟩,?_,?_,?_⟩
  · intro he
    have := congrArg Fin.val he
    simp at this
  · simp [predicate,h]
  simp [standard,h]

end

end FormalProof4FHE.LWE.GSWOneCircular.BridgeParity

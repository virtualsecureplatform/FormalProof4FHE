import FormalProof4FHE.LWE.GSWOneCircularDyadicProbeComparison

/-! # Projected checks on all but one hidden group of positions -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscChecks
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval)
open UniformCharge (independent)
open ExposedGroups (Records)

open CleanTrials (quiet)
open OuterLWE (value predicted)
open ExposedGroups (positions selected clear)
open LabeledProjection (Simulates)
open GroupGraph (glue restrict averaging)
open FreeSet (aux)

/-! ## Keeping one group of choices hidden at a fixed translation -/

section
variable (k : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Rows" => Finset (Fin (dimension k))
local notation "Qn" => Fin (FreeSet.amount k)
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "Idx" => Fin n
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Layout" => Fin (FreeSet.amount k) × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "A" e:arg u:arg => positions k (selected k e u)
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "fee" => IntervalFifteen.price k

theorem hidden (hk : FreeSet.Ready k) (e : Layout) (t : Ks)
    {F : offer} {ε : ℝ} (hc : Simulates k F ε) (z : Obs) :
    (𝔼 x : Qn → Jx, |value k µ F (FreshSphere.flip t (Transversal.pick e x)) z -
       score fair F|) ≤ fee ε := by
  let S := GroupOffsets.choices k e
  let r := GroupOffsets.enumerate k e
  let _ : Nonempty S := ⟨r (fun _ ↦ ⟨0,by positivity⟩)⟩
  let code (X : S) := ((SparseClique.encode (SparseSigns.half k) t t X.val).2,())
  have H := LabeledProjection.translated_bound k _ _
    (SparseSigns.energy k
      (GroupOffsets.plenty k e hk (by
        simpa using Nat.one_le_pow _ _ (Nat.zero_lt_succ k) :
          Fintype.card Unit ≤ (k+1)^SparseSigns.half k))
      t code) (fun _ ↦ F) (fun _ ↦ hc) (fun _ ↦ z)
  refine le_trans (le_of_eq ?_) H
  refine Fintype.expect_equiv r _ _ fun x ↦ ?_
  have hv : (r x).val = Transversal.pick e x := rfl
  simp only [hv]

theorem decompose (e : Grid) (t : Ks) (p : Qn ↪ Idx) (y : GroupGraph.Rest p → Jx) :
    ∃ t' : Ks, ∀ x : Qn → Jx,
      liftKey t e (glue p (x,y)) =
        FreshSphere.flip t' (Transversal.pick (restrict k e p) x) := by
  let Y : Rows := Finset.univ.image fun i : GroupGraph.Rest p ↦ e (i.val,y i)
  refine ⟨FreshSphere.flip t Y,?_⟩
  intro x
  let H := Transversal.pick (restrict k e p) x
  have he : A e (glue p (x,y)) = Y ∪ H := by
    ext i
    have hp (j) : ExposedGroups.selected k e (glue p (x,y)) j = e (j,glue p (x,y) j) := rfl
    have hr (a b) : restrict k e p (a,b) = e (p a,b) := rfl
    simp only [positions,Finset.mem_map,Finset.mem_univ,true_and,Finset.mem_union,Y,
      Finset.mem_image,H,Transversal.pick,hp,hr]
    constructor
    · rintro ⟨j,rfl⟩
      by_cases hj : j ∈ Set.range p
      · obtain ⟨a,rfl⟩ := hj
        exact Or.inr ⟨a,by rw [GroupGraph.at_inner]⟩
      have hjo : glue p (x,y) j = y ⟨j,hj⟩ := GroupGraph.at_outer p x y ⟨j,hj⟩
      exact Or.inl ⟨⟨j,hj⟩,by rw [hjo]⟩
    rintro (⟨i,rfl⟩|⟨i,rfl⟩)
    · exact ⟨i,by rw [GroupGraph.at_outer]⟩
    exact ⟨p i,by rw [GroupGraph.at_inner]⟩
  have hd : Disjoint Y H := by
    rw [Finset.disjoint_left]
    intro i hi hu
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    obtain ⟨l,_,hl⟩ := Finset.mem_image.mp hu
    exact j.property ⟨l,congrArg Prod.fst (e.injective (hl.trans hj.symm))⟩
  rw [he]
  change FreshSphere.flip t (Y ∪ H) = FreshSphere.flip (FreshSphere.flip t Y) H
  funext i
  by_cases hi : i ∈ Y
  · simp [FreshSphere.flip,hi,Finset.disjoint_left.mp hd hi]
  simp [FreshSphere.flip,hi]

end

/-! ## Checking any set of the visible positions on the projected batch -/

section
variable (k : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Dets" => Fin (dimension k) → ViewObserver k
local notation "Qn" => Fin (FreeSet.amount k)
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "fee" => IntervalFifteen.price k
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (aux k)

noncomputable def source (e : Grid) (t : Ks) (z : Obs) (G : (Seq) → (Obs) → ℝ) :=
  𝔼 u : All, expectation draw (fun Y ↦ G (ExposedGroups.selected k e u) (Y (liftKey t e u) + z))

noncomputable def uniform (e : Grid) (G : (Seq) → (Obs) → ℝ) :=
  𝔼 u : All, 𝔼 y, G (ExposedGroups.selected k e u) y

noncomputable def check (B : bag) (T : Where) (j : Seq) (y : Obs) :=
  clear k (T.map j) (B y)

theorem fixed {T : Where} {B : bag} (e : Grid) (t : Ks) (z : Obs)
    (hk : FreeSet.Ready k) {ε : ℝ}
    (p : Qn ↪ Idx) (ho : ∀ i ∈ T, i ∉ Set.range p)
    (h : ∀ j : Seq, ∃ F, Simulates k F ε ∧ ∀ y, eval k F y = check k B T j y) :
    source k e t z (check k B T) - uniform k e (check k B T) ≤ ε + fee ε := by
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  unfold source uniform
  rw [← Finset.expect_sub_distrib,averaging p]
  refine Finset.expect_le Finset.univ_nonempty fun y _ ↦ ?_
  let j := ExposedGroups.selected k e (glue p ((fun _ ↦ Classical.arbitrary Jx),y))
  obtain ⟨F,hc,hf⟩ := h j
  obtain ⟨t',ht⟩ := decompose k e t p y
  have he (x : Qn → Jx) : check k B T (ExposedGroups.selected k e (glue p (x,y))) =
      eval k F := by
    have hs (i) (hi : i ∈ T) : ExposedGroups.selected k e (glue p (x,y)) i = j i := by
      have h₁ : glue p (x,y) i = y ⟨i,ho i hi⟩ := GroupGraph.at_outer p x y ⟨i,ho i hi⟩
      have h₂ : glue p ((fun _ ↦ Classical.arbitrary Jx),y) i = y ⟨i,ho i hi⟩ :=
        GroupGraph.at_outer p _ _ ⟨i,ho i hi⟩
      change e (i,glue p (x,y) i) = e (i,glue p ((fun _ ↦ Classical.arbitrary Jx),y) i)
      rw [h₁,h₂]
    funext b
    rw [hf,check,check]
    rw [Finset.map_eq_image,Finset.map_eq_image,Finset.image_congr hs]
  refine le_trans ?_ (add_le_add le_rfl (hidden k hk (restrict k e p) t' hc z))
  rw [← Finset.expect_const (ι := Qn → Jx) Finset.univ_nonempty ε,
    ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [he x,independent,ht]
  let s := FreshSphere.flip t' (Transversal.pick (restrict k e p) x)
  change predicted k draw F s z - score fair F ≤ ε + |value k µ F s z - score fair F|
  linarith only [(abs_le.mp (hc s z)).1,le_abs_self (value k µ F s z - score fair F)]

theorem partial_check {T : Where} {B : bag} (e : Grid) (t : Ks) (z : Obs)
    (hk : FreeSet.Ready k) {b c : ℕ} {ε : ℝ}
    (hc : ∀ F : offer, Mixture wire F c → Simulates k F ε) {D : Dets}
    (hr : Records k D B) (hd : ∀ i, Mixture wire (D i) b) (ht : T.card + m ≤ n)
    (hc' : n*(b+2) ≤ c) :
    source k e t z (check k B T) - uniform k e (check k B T) ≤ ε + fee ε := by
  have hp : Fintype.card Qn ≤ Fintype.card ↥Tᶜ := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hp
  let p : Qn ↪ Idx := u.trans (Function.Embedding.subtype _)
  have ho : ∀ i ∈ T, i ∉ Set.range p := by
    rintro _ hi ⟨a,rfl⟩
    exact Finset.mem_compl.mp (u a).property hi
  refine fixed k e t z hk p ho fun j ↦ ?_
  obtain ⟨F,hf,he⟩ := quiet k hr hd (T.map j)
  refine ⟨F,hc F (PhaseTangent.enlarge k hf ?_),he⟩
  rw [Finset.card_map]
  exact (Nat.mul_le_mul_right _ (show T.card ≤ n by omega)).trans hc'

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscChecks

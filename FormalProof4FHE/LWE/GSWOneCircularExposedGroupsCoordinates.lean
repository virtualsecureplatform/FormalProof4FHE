import FormalProof4FHE.LWE.GSWOneCircularStablePairsSecurity

/-! # Disclosing selected positions outside one hidden block -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open FreeSet (amount)
open UniformCharge (eval raw)
open GroupOffsets (clique reaction)
open GroupGraph (table cell glue restrict averaging separate)
open UniformCharge (independent original)

/-! ## Revealing any coordinates outside a hidden clique -/

section
variable (k : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "Y" => Affine.Body k
local notation "Rows" => Finset (Fin (dimension k))
local notation "Qn" => Fin (FreeSet.amount k)
local notation "Jx" => Fin ((2*(k+1)^4))
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)

def selected (e : Grid) (x : All) : Seq :=
  ⟨fun i ↦ e (i,x i), fun _ _ h ↦ congrArg Prod.fst (e.injective h)⟩

def positions (s : Seq) : Rows := Finset.univ.map s

noncomputable def adjust (s : Seq) : Y :=
  -ActiveProducts.correction k (positions k s)

theorem expand (e : Grid) (x : All) :
    adjust k (selected k e x) =
      table (fun i j a b ↦ if i = j then 0 else cell k (e (i,a)) (e (j,b))) x := by
  simp only [adjust,positions,← GroupGraph.sum,Finset.sum_map]
  unfold GroupGraph.table
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : i = j
  · subst j
    simp [selected,GroupGraph.diagonal]
  simp [h,selected]
  rfl

def Depends {α : Type} (T : Where) (f : (Seq) → α) :=
  ∀ s r, (∀ i ∈ T, s i = r i) → f s = f r

/-- The circuit may be chosen after seeing the positions indexed by T.
The other positions need only contain one block large enough for the LWE comparison. -/
theorem reveal {b : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    {T : Where} (ht : T.card + m ≤ n) (e : Grid)
    (F : (Seq) → offer) (hf : ∀ s, Mixture wire (F s) b) (hd : Depends k T F) :
    (𝔼 x : All, |reaction k (F (selected k e x)) (adjust k (selected k e x))|) ≤ δ := by
  let _ : Nonempty Jx := ⟨⟨0,by positivity⟩⟩
  have hp : Fintype.card Qn ≤ Fintype.card ↥Tᶜ := by
    rw [Fintype.card_fin,Fintype.card_coe,Finset.card_compl,Fintype.card_fin]
    omega
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le hp
  let p : Qn ↪ Idx := u.trans (Function.Embedding.subtype _)
  have ho : ∀ i ∈ T, i ∉ Set.range p := by
    rintro _ hi ⟨a,rfl⟩
    exact Finset.mem_compl.mp (u a).property hi
  let qf (i j : Idx) (a b : Jx) := if i = j then 0 else cell k (e (i,a)) (e (j,b))
  rw [averaging p (fun x : All ↦ |reaction k (F (selected k e x)) (adjust k (selected k e x))|)]
  apply Finset.expect_le Finset.univ_nonempty
  intro y _
  obtain ⟨z,v,he⟩ := separate p qf y
  let r := selected k e (glue p ((fun _ ↦ Classical.arbitrary Jx),y))
  refine le_trans (le_of_eq ?_) (GroupOffsets.mean k hu (restrict k e p) (F r) (hf r) v z)
  refine Finset.expect_congr rfl fun x _ ↦ ?_
  have hv : F (selected k e (glue p (x,y))) = F r := by
    refine hd _ _ fun i hi ↦ ?_
    have h := GroupGraph.at_outer p x y ⟨i,ho i hi⟩
    have h' := GroupGraph.at_outer p (fun _ ↦ Classical.arbitrary Jx) y ⟨i,ho i hi⟩
    exact congrArg (fun a ↦ e (i,a)) (h.trans h'.symm)
  have hq : (fun i j ↦ qf (p i) (p j)) =
      (fun i j a b ↦ if i = j then 0 else
        cell k ((restrict k e p) (i,a)) ((restrict k e p) (j,b))) := by
    funext i j a b
    by_cases h : i = j
    · subst j
      simp [qf]
    simp only [qf,ite_eq_right (p.injective.ne h),ite_eq_right h]
    rfl
  rw [hv,expand,he,hq,GroupGraph.inside]

end

/-! ## Signed products of efficient tests on exposed coordinates -/

section
variable (k : ℕ) {n : ℕ}
local notation "m" => amount k
local notation "offer" => ViewObserver k
local notation "wire" => StoredParity.Circuit.wires k
local notation "fair" => GSWOneCircular.ideal (native k) (dimension k) (publicSamples k)
local notation "Obs" => HelperEntropy.Observation k
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Seq" => Fin n ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "Dets" => Fin (dimension k) → ViewObserver k

noncomputable def gap (s : Seq) (f : Obs → ℝ) :=
  expectation (raw k) (fun x ↦ f (x+(0,adjust k s))) - 𝔼 x, f x

theorem raw_eq (s : Seq) (F : offer) :
    gap k s (eval k F) = reaction k F (adjust k s) := by
  rw [gap,independent,reaction,SecretFilter.translated,← original]
  refine congrArg (fun a : ℝ ↦ a - score fair F) ?_
  apply congrArg (expectation (raw k))
  funext x
  simp only [eval,NativeShift.shifted,IntervalCover.Circuit.Gates.Decode.unpack,
    readView_storeTranscript]

theorem minus (s : Seq) (f g : Obs → ℝ) :
    gap k s (fun x ↦ f x - g x) = gap k s f - gap k s g := by
  rw [gap,gap,gap,SquaredBias.expectation_sub,Finset.expect_sub_distrib]
  ring

noncomputable def cost (e : Grid) (f : (Seq) → Obs → ℝ) :=
  𝔼 x : All, |gap k (selected k e x) (f (selected k e x))|

theorem splitCost (e : Grid) (f g : (Seq) → Obs → ℝ) :
    cost k e (fun s x ↦ f s x - g s x) ≤ cost k e f + cost k e g := by
  rw [cost,cost,cost,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun x _ ↦ ?_
  rw [minus]
  exact abs_sub _ _

noncomputable def sign (D : offer) (x : Obs) :=
  (1 - eval k D x) - eval k D x

theorem signed {b u r : ℕ} {δ : ℝ} (hu : GroupOffsets.Bound k b δ)
    {T : Where} (ht : T.card + m ≤ n) (e : Grid)
    (D : Dets) (hd : ∀ i, Mixture wire (D i) u)
    (S : Where) (hs : S ⊆ T) (F : (Seq) → offer)
    (hf : ∀ s, Mixture wire (F s) r) (hw : Depends k T F)
    (hr : r + S.card*(u+2) ≤ b) :
    cost k e (fun s x ↦ eval k (F s) x * ∏ i ∈ S, sign k (D (s i)) x) ≤ 2^S.card * δ := by
  induction S using Finset.induction_on generalizing r F with
  | empty =>
    rw [Finset.card_empty,zero_mul,add_zero] at hr
    simp only [Finset.card_empty,pow_zero,one_mul,Finset.prod_empty,mul_one,cost,raw_eq]
    exact reveal k hu ht e F (fun s ↦ TableMoment.grow (hf s) hr) hw
  | @insert a S ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.succ_mul] at hr
    let pos := fun s : Seq ↦ NativeOrbit.jointly (F s) (StablePairs.inverse k (D (s a)))
    let neg := fun s : Seq ↦ NativeOrbit.jointly (F s) (D (s a))
    have hp : Depends k T pos := by
      intro s t h
      simp only [pos,hw s t h,h a (hs (Finset.mem_insert_self ..))]
    have hn : Depends k T neg := by
      intro s t h
      simp only [neg,hw s t h,h a (hs (Finset.mem_insert_self ..))]
    have ha' := Finset.insert_subset_iff.mp hs
    have h₁ := ih ha'.2 pos (fun s ↦ NativeOrbit.jointly_size (hf s)
      (NativeReserve.invert (hd (s a)))) hp (by omega)
    have h₂ := ih ha'.2 neg (fun s ↦ NativeOrbit.jointly_size (hf s) (hd (s a))) hn (by omega)
    rw [Finset.card_insert_of_notMem ha,pow_succ,mul_right_comm,mul_two]
    refine le_trans (le_of_eq ?_) ((splitCost k e _ _).trans (add_le_add h₁ h₂))
    apply congrArg (cost k e)
    funext s x
    have hj (G H : offer) : eval k (NativeOrbit.jointly G H) x = eval k G x * eval k H x :=
      NativeOrbit.agree _ _ _
    simp only [pos,neg,hj,StablePairs.reverse,Finset.prod_insert ha,sign]
    ring

end

end FormalProof4FHE.LWE.GSWOneCircular.ExposedGroups

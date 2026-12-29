import FormalProof4FHE.LWE.GSWOneCircularDiscChecksCharge

/-! # Dyadic phases with a reader-selected set of vertices -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.DiscGroups
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open UniformCharge (eval)

open PhaseGroups (Keeps)
open ExposedGroups (positions selected clear)
open FreeSet (aux)
open scoped ComplexConjugate
open FreshSphere (flip)
open DiscChecks (charge kept Discount)
open DyadicProbe (Root phase wave)

/-! ## Factoring the phases and recording the retained positions -/

section
variable (k r : ℕ) {n : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "Rows" => Finset (Fin (dimension k))
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "Idx" => Fin n
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "A" e:arg u:arg => positions k (selected k e u)
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1))
local notation "Q" => (2^(r+1):ℕ)
local notation "I" => Fin (dimension k)
local notation "Ix" => Fin (2*(k+1)^4)

noncomputable def sign (b : Bool) : Equiv.Perm (Fin Q) :=
  if b then Equiv.neg _ else Equiv.refl _

theorem sign_one {ω : ℂ} (hw : Root r ω) (x : Fin Q) :
    phase r ω x * phase r ω (sign r true x) = 1 := hw.cancel x

theorem flip_product {ω : ℂ} (hw : Root r ω) (t : Ks) (S : Rows) (x : Rot) :
    wave k r ω (flip t S) x =
      wave k r ω t x * ∏ i ∈ S, phase r ω (sign r (t i) (x i)) := by
  have he : S = Finset.univ ∩ S := (Finset.univ_inter _).symm
  rw [DyadicProbe.product,DyadicProbe.product]
  conv_rhs => rhs; rw [he,← Finset.prod_ite_mem]
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : i ∈ S <;> cases ht : t i <;> simp [FreshSphere.flip,h,ht,sign_one r hw]
  rfl

noncomputable def choice (e : Grid) (t : Ks) (x : Rot) (j : Fin n) (i : Ix) :=
  sign r (t (e (j,i))) (x (e (j,i)))

theorem unpack {ω : ℂ} (hw : Root r ω) (e : Grid) (t : Ks) (u : All) (x : Rot) :
    wave k r ω (flip t (A e u)) x =
      wave k r ω t x * ∏ j, phase r ω (choice k r e t x j (u j)) := by
  rw [flip_product k r hw,positions,Finset.prod_map]
  rfl

theorem marginal (e : Grid) (t : Ks) : DiscPacking.Marginal (choice k r e t) := by
  intro j f
  let h : Ix ↪ I := ⟨fun i ↦ e (j,i),fun _ _ hh ↦ congrArg Prod.snd (e.injective hh)⟩
  let l : Equiv.Perm (Ix → Fin Q) := Equiv.piCongrRight fun i ↦ sign r (t (h i))
  refine (WordPacking.projected h (fun y ↦ f (l y))).trans ?_
  exact Fintype.expect_equiv l _ _ fun _ ↦ rfl

noncomputable def entries (ω : ℂ) (e : Grid) (t : Ks) (B : Rows) (x : Rot) (j : Fin n) (i : Ix) :=
  if e (j,i) ∉ B then phase r ω (choice k r e t x j i) else 0

theorem exact_row {ω : ℂ} (hw : Root r ω) (e : Grid) (t : Ks) (B : Rows) (x : Rot) (u : All) (f : ℝ) :
    PhasePacking.row (entries k r ω e t B x) (wave k r ω t x * f) u =
      wave k r ω (FreshSphere.flip t (A e u)) x * (↑(f * clear k (A e u) B) : ℂ) := by
  have h : Disjoint (A e u) B ↔ ∀ j ∈ (Finset.univ : Finset (Fin n)), e (j,u j) ∉ B := by
    simp [positions,ExposedGroups.selected,Finset.disjoint_left]
    rfl
  rw [unpack k r hw,PhasePacking.row,clear]
  simp only [entries, Finset.prod_ite_zero, h]
  split <;> push_cast <;> ring

theorem size_entry {ω : ℂ} (hw : Root r ω) (e : Grid) (t : Ks)
    (B : bag) (x : Rot) (u : All) (y : Obs) (g : Idx) :
    ‖entries k r ω e t (B y) x g (u g)‖ = kept k B g (ExposedGroups.selected k e u) y := by
  change _ = if e (g,u g) ∉ B y then (1:ℝ) else 0
  unfold entries
  split
  · exact hw.norm _
  exact norm_zero

end

/-! ## Pointwise comparison with a product on visible positions -/

section
variable (k r : ℕ) {n : ℕ}
local notation "offer" => ViewObserver k
local notation "Ks" => Bits (dimension k)
local notation "Obs" => HelperEntropy.Observation k
local notation "µ" => noise k
local notation "bag" => HelperEntropy.Observation k → Finset (Fin (dimension k))
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Where" => Finset (Fin n)
local notation "liftKey" t:arg e:arg u:arg =>
  FreshSphere.flip t (positions k (ExposedGroups.selected k e u))
local notation "Rot" => Fin (dimension k) → Fin (2^(r+1))
local notation "δ" θ:arg => DiscClip.slack (2^(r+1)) θ
local notation "K" => (k+1)
local notation "decay" => (1/2:ℝ)^width (FreeSet.index k)
local notation "draw" => OuterLWE.draw k (noise k) (FreeSet.index k) (aux k)
local notation "Batch" => Bits (dimension k) → HelperEntropy.Observation k

theorem point {a θ : ℝ} (hk : PhaseBudget.Ready k a) (hn : PhaseBudget.Fits k n)
    {ω : ℂ} (hw : Root r ω) (hs : DyadicProbe.Separated r θ)
    (hc : Discount (2/a + δ θ) θ) (T : Where)
    (e : Grid) (t : Ks) (B : bag) (F : offer) (D : (All) → offer)
    (hg : Keeps k e B F D) (Z : (Rot) → Obs) (Y : Batch) (hy : Y ∈ support draw) :
    ‖𝔼 u, DyadicProbe.read k r ω (liftKey t e u)
      (fun x ↦ PairBalance.test k (D u) (Y (liftKey t e u) + Z x))‖ ≤
    ((K:ℕ):ℝ) * (𝔼 x, 𝔼 u,
      charge k (2/a + δ θ) θ B T (ExposedGroups.selected k e u) (Y (liftKey t e u) + Z x)) +
      3*decay := by
  obtain ⟨tag,base,he⟩ := PhaseGroups.tagger k e t draw
    (OuterLWE.factors k µ (FreeSet.index k) (aux k)) Y hy
  let J := Fin (aux k) → Fin (2*n+1)
  have hl : Fintype.card J ≤ (2*n+1)^aux k := by simp [J]
  let v := fun (j : J) (x : Rot) ↦ entries k r ω e t (B (base j + Z x)) x
  let b := fun (j : J) (x : Rot) ↦ wave k r ω t x * (eval k F (base j + Z x):ℂ)
  have hv (j : J) : DiscPacking.Select (phase r ω) (choice k r e t) (v j) := by
    intro x g₀ i
    dsimp only [v,entries]
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hb (j : J) (x : Rot) : ‖b j x‖ ≤ 1 := by
    unfold b
    rw [norm_mul,DyadicProbe.norm_wave k r ω hw,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact PhaseGroups.eval_unit k F _
  have h := DiscPacking.apply k hk hn (hs.2.2 ω hw) hl tag (marginal k r e t) hv (f := b) hb
  unfold Keeps at hg
  unfold DyadicProbe.read
  rw [Finset.expect_comm]
  simp only [v,b,exact_row k r hw] at h
  simp only [he,hg]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity)) le_rfl)
  refine Finset.expect_le_expect fun x _ ↦ Finset.expect_le_expect fun u _ ↦ ?_
  refine le_trans ?_ (DiscChecks.drop k hc B T _ _)
  unfold charge DiscPacking.radii
  refine le_of_eq (Finset.prod_congr rfl ?_)
  intro g _
  rw [Fintype.card_fin,size_entry k r hw e t B,add_assoc]

end

end FormalProof4FHE.LWE.GSWOneCircular.DiscGroups

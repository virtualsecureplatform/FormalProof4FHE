import FormalProof4FHE.LWE.GSWOneCircularSwitchMenu
import FormalProof4FHE.LWE.GSWOneCircularSubset

/-! # A smaller LWE block inside a retained triangular table -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner
open GSWQuadraticPreimageGSW GSWGadget Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle TFHE.NoiseBounds

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e : Fin d ⊕ Fin (n-d) ≃ Fin n) {r : ℕ} (u : Fin r ⊕ Fin (d-r) ≃ Fin d)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "SmallBatch" => BatchTranscript (ZMod q) r M
local notation "Out" => Masks q (d-r) M

def nest : Fin r ⊕ Fin (n-r) ≃ Fin n :=
  let h : n-r = d-r + (n-d) := by
    have hd := Fintype.card_congr e
    have hr := Fintype.card_congr u
    simp only [Fintype.card_sum,Fintype.card_fin] at hd hr
    omega
  (Equiv.sumCongr (Equiv.refl _) ((finCongr h).trans finSumFinEquiv.symm)).trans
    ((Equiv.sumAssoc _ _ _).symm.trans ((Equiv.sumCongr u (Equiv.refl _)).trans e))

omit [NeZero q] in
theorem nested {m : ℕ} (X : BatchTranscript (ZMod q) r m) :
    pad e (pad u X) = pad (nest e u) X := by
  refine Prod.ext ?_ rfl
  ext i j
  obtain ⟨v,rfl⟩ := (nest e u).surjective i
  change Sum.elim (masks u (X.1,0)) (0 : Masks q (n-d) m) (e.symm (nest e u v)) j =
    Sum.elim X.1 (0 : Masks q (n-r) m) ((nest e u).symm (nest e u v)) j
  rw [Equiv.symm_apply_apply]
  cases v with
  | inl i =>
    simp [nest]
    change Sum.elim X.1 (0 : Masks q (d-r) m) (u.symm (u (.inl i))) j = X.1 i j
    rw [Equiv.symm_apply_apply]
    rfl
  | inr i =>
    simp only [nest,Equiv.trans_apply,Equiv.sumCongr_apply,Sum.map_inr]
    generalize finSumFinEquiv.symm (finCongr _ i) = y
    cases y with
    | inl t =>
      simp
      change Sum.elim X.1 (0 : Masks q (d-r) m) (u.symm (u (.inr t))) j = 0
      rw [Equiv.symm_apply_apply]
      rfl
    | inr t =>
      simp
      rfl

def rest (b : Bits (d-r)) (B : Out) : Half :=
  (masks u (0,B),vecMul (binaryEmbed b) B)

def shift (b : Bits (d-r)) (T : Half) : SmallBatch :=
  let C := (masks u).symm T.1
  (C.1,T.2 - vecMul (binaryEmbed b) C.2)

omit [NeZero q] in
theorem phase_eq (s : Bits r) (b : Bits (d-r)) (T : Half) :
    phase g p (shift g p u b T) s = phase g p T (join u Bool (s,b)) := by
  let C := (masks u).symm T.1
  have h := joined u s b C.1 C.2
  rw [Prod.mk.eta,show masks u C = _ from (masks u).apply_symm_apply _] at h
  change T.2 - vecMul (binaryEmbed b) C.2 - vecMul (binaryEmbed s) C.1 =
    T.2 - vecMul _ T.1
  rw [h]
  abel

theorem score_eq (s : Bits r) (b : Bits (d-r)) (a : Raw) :
    score (Twin.fixed χ M (join u Bool (s,b))) (onHalf g p D e a) =
      𝔼 B : Out, score (Twin.fixed χ M s) (onHalf g p D (nest e u) (pad e (rest g p u b B) + a)) := by
  have h : evalDist (Twin.fixed χ M (join u Bool (s,b)) >>= onHalf g p D e a) =
      evalDist (do
        let B ← $ᵗ Out
        Twin.fixed χ M s >>= onHalf g p D (nest e u) (pad e (rest g p u b B) + a)) := by
    simp only [Twin.fixed,bind_assoc,pure_bind,onHalf,Fixed.shifted]
    conv_lhs => rw [← split_draw (masks u), evalDist_bind_bind_swap]
    refine evalDist_bind_congr' _ fun B ↦ ?_
    refine evalDist_bind_congr' _ fun A ↦ ?_
    refine evalDist_bind_congr' _ fun f ↦ ?_
    rw [joined,add_right_comm _ (vecMul (binaryEmbed b) B)]
    have he := pad_add u (A,vecMul (binaryEmbed s) A + f) B (vecMul (binaryEmbed b) B)
    simp only at he
    rw [he,pad_sum,nested,add_assoc]
    rfl
  unfold score
  rw [probOutput_congr rfl h,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem change_eq (s : Bits r) (b : Bits (d-r)) (a : Raw) (T : Half) :
    sensitivity g p D e χ a T (join u Bool (s,b)) =
      𝔼 B : Out, sensitivity g p D (nest e u) χ (pad e (rest g p u b B) + a)
        (shift g p u b T) s := by
  rw [normalize]
  simp only [sensitivity,score_eq g p e u,Finset.expect_sub_distrib]
  refine congrArg (fun x : ℝ ↦ x - _) ?_
  refine Finset.expect_congr rfl fun B _ ↦ ?_
  have hz (v : Fin M → ZMod q) : pad u ((0,v) : SmallBatch) = (0,v) := by
    refine Prod.ext ?_ rfl
    ext i j
    change Sum.elim (0 : Masks q r M) (0 : Out) (u.symm i) j = _
    cases u.symm i <;> rfl
  rw [add_left_comm,← phase_eq,← affine_score,← nested,hz]

theorem condition {ε : ℝ} (hc : Controlled g p (nest e u) χ D ε)
    (a : Raw) (T : Bits d → Half)
    (ht : ∀ s b, T (join u Bool (s,b)) = T (join u Bool (Parity.emptyBits,b))) :
    (𝔼 x, |sensitivity g p D e χ a (T x) x|) ≤ ε := by
  let F := fun x ↦ |sensitivity g p D e χ a (T x) x|
  change (𝔼 x, F x) ≤ ε
  rw [← Fintype.expect_equiv (join u Bool) (fun x ↦ F (join u Bool x)) F (fun _ ↦ rfl),
    ← Finset.univ_product_univ,Finset.expect_product,Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_
  simp only [F,ht,change_eq g p e u]
  refine le_trans (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _) ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun _ _ ↦ hc _ _

theorem outside_eq (S : Finset (Fin d)) (hs : r ≤ Sᶜ.card)
    (s : Bits r) (b : Bits (d-r)) (i : Fin d) (hi : i ∈ S) :
    join (Interaction.layout hs) Bool (s,b) i =
      join (Interaction.layout hs) Bool (Parity.emptyBits,b) i := by
  obtain ⟨t,rfl⟩ := (Interaction.layout hs).surjective i
  cases t with
  | inl x =>
    have hx : Interaction.layout hs (.inl x) ∈ Sᶜ :=
      Interaction.inside_sub hs (((Interaction.inside hs).orderIsoOfFin
        (Interaction.inside_card hs)) x).property
    exact (Finset.mem_compl.mp hx hi).elim
  | inr x => simp [join]

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {r : ℕ → ℕ} {P : Polynomial ℕ}

theorem stars (hl : Hard r) (D : ∀ k, ViewObserver k) (hd : Small D P)
    {h : ℕ → ℕ} (hh : Slack h)
    (S : ∀ k, Finset (Fin (cubic k))) (hs : ∀ᶠ k in Filter.atTop, r k ≤ (S k)ᶜ.card) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (source (mixed k (h k) (S k)) (narrow k)))) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P 1 hl
  have hn := negligible_ofReal_add (negligible_error hh) hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1,hs] with k hk ht hu
  obtain ⟨Z,pick,hz,hpick⟩ := local_fit k (h k) _ (S k) hk le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : 0 ≤ measured k (D k) (source (mixed k (h k) (S k)) (narrow k)) := abs_nonneg _
  refine (le_mul_of_one_le_left hn' hp).trans ?_
  apply bound _ _ _ _ _ _ _ Z pick _ _ hm (distance hk ht hz)
  intro x u
  refine condition _ _ _ (Interaction.layout hu) _ _ ?_ x (fun s ↦ u (pick s)) ?_
  swap
  · intro s b
    exact congrArg u (hpick _ _ (outside_eq (S k) hu s b))
  intro a t
  exact hc k _ (hd k) _ (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)

theorem exterior (hl : Hard r) (hr : ∀ᶠ k in Filter.atTop, r k ≤ cubic k)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) -
        2 * (count k:ℝ) * challenge k (D k)|) := by
  obtain ⟨ε,hε,h⟩ := uniform_menu P 1 hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [hr] with k hk
  apply ENNReal.ofReal_le_ofReal
  apply Separate.bound _ _ _ _ _ _ (by change 0 < count k; unfold count errorCount publicSamples; omega)
    (separated k)
  intro x t
  refine condition _ _ _ (Prefix.splitAt hk) _ _ ?_ x (fun _ ↦ t) (fun _ _ ↦ rfl)
  intro z v
  exact h k _ (hd k) _ (fun _ ↦ z) (fun _ ↦ v) (fun _ ↦ ⟨0,by simp⟩)

theorem challenge_iff (hl : Hard r) (hr : ∀ᶠ k in Filter.atTop, r k ≤ cubic k)
    (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (challenge k (D k))) := by
  have ha := exterior hl hr D hd
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add ha hc)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hp : 1 ≤ count k := by unfold count errorCount publicSamples; omega
    have hv : 1 ≤ (count k:ℝ) := by exact_mod_cast hp
    have hn : 0 ≤ challenge k (D k) := abs_nonneg _
    refine le_trans (le_mul_of_one_le_left hn (by linarith : (1:ℝ) ≤ 2 * (count k:ℝ))) ?_
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (abs_sub_comm _ _).le)
  · intro hc
    have ht : negligible (fun k ↦ ENNReal.ofReal (2 * (count k:ℝ) * challenge k (D k))) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hc (2 * rowPolynomial))
      intro k
      rw [Polynomial.eval_mul,Polynomial.eval_ofNat,rowPolynomial_eval,← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_mul,Nat.cast_ofNat]
    refine negligible_of_le ?_ (negligible_ofReal_add ha ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp (le_abs_self _)

theorem circular_iff (hl : Hard r)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {slack : ℕ → ℕ} (hh : Slack slack)
    (U : ∀ k, Finset (Fin (cubic k))) (hs : ∀ᶠ k in Filter.atTop, r k ≤ (U k)ᶜ.card) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |∑ c : Triangle.Index (cubic k), step k (slack k) (U k) (D k) c|) := by
  have hr : ∀ᶠ k in Filter.atTop, r k ≤ cubic k := by
    filter_upwards [hs] with k hk
    exact hk.trans (by simp [Finset.card_compl])
  rw [challenge_iff hl hr D hd]
  have hb := negligible_ofReal_add (compression D) (stars hl D hd hh U hs)
  have he (i : ℕ) :
      |challenge i (D i) - (|∑ c : Triangle.Index (cubic i), step i (slack i) (U i) (D i) c|)| ≤
        |target i (D i) - challenge i (D i)| +
          measured i (D i) (source (mixed i (slack i) (U i)) (narrow i)) := by
    refine (abs_sub_le _ (target i (D i)) _).trans ?_
    rw [abs_sub_comm (challenge i (D i))]
    exact add_le_add le_rfl (Menu.approximation _ _ _ _)
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans
      ((abs_sub_comm _ _).le.trans (he i)))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (he i))

variable (hr : ∀ k, r k ≤ cubic k)

def tailSet (k : ℕ) : Finset (Fin (cubic k)) :=
  (Finset.univ.map (Fin.castLEEmb (hr k)))ᶜ

theorem tail_card (k : ℕ) : (tailSet hr k)ᶜ.card = r k := by
  simp [tailSet]

theorem tail_mem (k : ℕ) (i : Fin (cubic k)) : i ∈ tailSet hr k ↔ r k ≤ i.val := by
  rw [tailSet,Finset.mem_compl,Finset.mem_map]
  constructor
  · intro hn
    by_contra! h
    exact hn ⟨⟨i.val,h⟩,Finset.mem_univ _,Fin.ext rfl⟩
  · rintro h ⟨x,_,rfl⟩
    exact x.isLt.not_ge h

theorem restored (k h : ℕ) :
    path k h (tailSet hr k) ((r k).choose 2) = genuineSignal k := by
  funext s c
  unfold path
  split
  · rfl
  next hn =>
    have ht : touches (tailSet hr k) c := by
      obtain ⟨i,j,hij,he⟩ := Triangle.covers c
      refine ⟨i,j,hij,he,Or.inr ((tail_mem hr _ _).mpr ?_)⟩
      by_contra! hj
      apply hn
      rw [← he]
      exact (Triangle.rank_lt _ _ hij).trans_le (Nat.choose_le_choose 2 hj)
    exact ite_eq_left ht

def edge (k : ℕ) : Triangle.Index (r k) ↪ Triangle.Index (cubic k) :=
  Fin.castLEEmb (Nat.choose_le_choose 2 (hr k))

theorem prefix_sum (k h : ℕ) (D : ViewObserver k) :
    ∑ c : Triangle.Index (cubic k), step k h (tailSet hr k) D c =
    ∑ i : Triangle.Index (r k), step k h (tailSet hr k) D (edge hr k i) := by
  rw [total]
  let F := fun t ↦ signed k D (path k h (tailSet hr k) t)
  have he (i : Triangle.Index (r k)) :
      step k h (tailSet hr k) D (edge hr k i) = F (i.val+1) - F i.val := by
    unfold step
    rw [← single]
    rfl
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (i+1) - F i),Finset.sum_range_sub]
  have hz : path k h (tailSet hr k) 0 = mixed k h (tailSet hr k) := by funext s c; simp [path]
  unfold F
  rw [restored,hz]

theorem prefix_iff (hl : Hard r) (D : ∀ k, ViewObserver k) (hd : Small D P) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |∑ i : Triangle.Index (r k), step k (reserve k) (tailSet hr k) (D k) (edge hr k i)|) := by
  have he := circular_iff hl D hd reserve_slack (tailSet hr)
    (Filter.Eventually.of_forall fun k ↦ (tail_card hr k).ge)
  simp_rw [prefix_sum] at he
  exact he

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu.Inner

import Mathlib.Combinatorics.Pigeonhole
import FormalProof4FHE.LWE.GSWOneCircularSwitchPaired
import FormalProof4FHE.LWE.GSWOneCircularReorderSecurity

/-! # Gate budgets and unobserved internal pairs of the fresh GSW key -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Gates
open GSWSampling GSWStoredSecurityView GSWMixedStoredView Restriction Prediction Extrapolate
  Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n m d k b : ℕ} {X : Type}

def determines (V U : Finset (X → Bool)) : Prop :=
  ∀ x y : X, (∀ v ∈ V, v x = v y) → ∀ u ∈ U, u x = u y

theorem inputs_used {S T : Signals X} (h : Builds S T b) :
    ∀ U : Finset (X → Bool), (↑U : Signals X) ⊆ T →
      ∃ V : Finset (X → Bool), (↑V : Signals X) ⊆ S ∧ V.card ≤ U.card + b ∧ determines V U := by
  classical
  induction h with
  | wires h =>
    exact fun U hu ↦ ⟨U,hu.trans h,by simp,fun _ _ he ↦ he⟩
  | constant S c =>
    intro U hu
    refine ⟨∅,by simp,by simp,?_⟩
    intro x y _ u h
    rw [show u = fun _ ↦ c from hu h]
  | @gate S a b ha hb g =>
    intro U hu
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      exact ⟨∅,by simp,by simp,fun _ _ he ↦ he⟩
    refine ⟨{a,b},by simp [Set.subset_def]; grind,?_,?_⟩
    · have := Finset.card_pos.mpr h
      have := Finset.card_insert_le a ({b} : Finset (X → Bool))
      simp only [Finset.card_singleton] at this
      omega
    · intro x y he u h
      rw [show u = fun v ↦ g (a v) (b v) from hu h]
      simp [he a (by simp),he b (by simp)]
  | @parallel S T W b c _ _ ih jh =>
    intro U hu
    let A := U.filter fun f ↦ f ∈ T
    let B := U.filter fun f ↦ f ∉ T
    obtain ⟨V,hv,lv,dv⟩ := ih A (fun _ h ↦ (Finset.mem_filter.mp h).2)
    obtain ⟨Z,hz,lz,dz⟩ := jh B (by
      intro f hf
      obtain ⟨hi,hn⟩ := Finset.mem_filter.mp hf
      exact (hu hi).resolve_left hn)
    refine ⟨V ∪ Z,by simpa using Set.union_subset hv hz,?_,?_⟩
    · have he : A.card + B.card = U.card := Finset.card_filter_add_card_filter_not _
      have := Finset.card_union_le V Z
      omega
    · intro x y h f hf
      by_cases ht : f ∈ T
      · exact dv x y (fun v h' ↦ h v (Finset.mem_union_left _ h')) f
          (Finset.mem_filter.mpr ⟨hf,ht⟩)
      · exact dz x y (fun v h' ↦ h v (Finset.mem_union_right _ h')) f
          (Finset.mem_filter.mpr ⟨hf,ht⟩)
  | series _ _ ih jh =>
    intro U hu
    obtain ⟨V,hv,lv,dv⟩ := jh U hu
    obtain ⟨Z,hz,lz,dz⟩ := ih V hv
    exact ⟨Z,hz,by omega,fun x y h ↦ dv x y (dz x y h)⟩
  | budget _ h ih =>
    intro U hu
    obtain ⟨V,hv,lv,dv⟩ := ih U hu
    exact ⟨V,hv,by omega,dv⟩

abbrev Paint (n m : ℕ) := Fin n → ZMod m

variable [NeZero m]

def same (i j : Fin n) (f : Paint n m) : ℕ := if f i = f j then 1 else 0

theorem collision (i j : Fin n) (h : i ≠ j) :
    m * (∑ f : Paint n m, same i j f) = Fintype.card (Paint n m) := by
  let e := fun c : ZMod m ↦ Equiv.addRight (fun v : Fin n ↦ if v = i then c else 0)
  have he (f : Paint n m) : (∑ c : ZMod m, same i j (e c f)) = 1 := by
    have hx (c : ZMod m) : same i j (e c f) = if c = f j - f i then 1 else 0 := by
      simp [same,e,Ne.symm h,eq_sub_iff_add_eq,add_comm]
    simp [hx]
  calc
    _ = ∑ _ : ZMod m, ∑ f : Paint n m, same i j f := by simp [ZMod.card]
    _ = ∑ c : ZMod m, ∑ f : Paint n m, same i j (e c f) :=
      Finset.sum_congr rfl fun c _ ↦ (Fintype.sum_equiv (e c) _ _ (fun _ ↦ rfl)).symm
    _ = _ := by rw [Finset.sum_comm]; simp [he]

abbrev Pairs (n : ℕ) := Finset (Triangle.Index n)

def bad (A : Pairs n) (f : Paint n m) :=
  A.filter fun u ↦ f (Half.pair u).1 = f (Half.pair u).2

theorem sparse (A : Pairs n) : ∃ f : Paint n m, m * (bad A f).card ≤ A.card := by
  obtain ⟨f,_,hf⟩ := Finset.exists_min_image Finset.univ
    (fun f : Paint n m ↦ (bad A f).card) Finset.univ_nonempty
  refine ⟨f,?_⟩
  have he (g : Paint n m) :
      (bad A g).card = ∑ u ∈ A, same (Half.pair u).1 (Half.pair u).2 g := by
    simp [bad,same]
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α := Paint n m))
  calc
    _ = ∑ _ : Paint n m, m * (bad A f).card := by simp [mul_comm]
    _ ≤ ∑ g : Paint n m, m * (bad A g).card :=
      Finset.sum_le_sum fun g hg ↦ Nat.mul_le_mul_left m (hf g hg)
    _ = _ := by
      simp_rw [he,Finset.mul_sum]
      rw [Finset.sum_comm]
      have hx (u : Triangle.Index n) : (Half.pair u).1 ≠ (Half.pair u).2 := by
        obtain ⟨i,j,h,rfl⟩ := Triangle.covers u
        simpa [Half.pair_rank] using h.ne
      refine Eq.trans (b := ∑ _ ∈ A, Fintype.card (Paint n m))
        (Finset.sum_congr rfl fun u _ ↦ ?_) ?_
      · rw [← Finset.mul_sum]
        exact collision _ _ (hx u)
      · simp

theorem independent (A : Pairs n) (h : A.card + m * (m*d) ≤ m*n) :
    ∃ S : Groups n, d ≤ S.card ∧
      ∀ u ∈ A, (Half.pair u).1 ∈ S → (Half.pair u).2 ∉ S := by
  obtain ⟨f,hf⟩ := sparse (m := m) A
  let J := (bad A f).image (fun u ↦ (Half.pair u).1)
  have hj : J.card ≤ (bad A f).card := Finset.card_image_le
  have hs : m*d ≤ Jᶜ.card := by
    rw [Finset.card_compl,Fintype.card_fin]
    have hl : (bad A f).card + m*d ≤ n := by
      apply le_of_mul_le_mul_left _ (NeZero.pos m)
      rw [mul_add]
      omega
    omega
  obtain ⟨c,_,hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := Jᶜ) (t := Finset.univ) (f := f) (n := d)
    (fun _ _ ↦ Finset.mem_univ _) Finset.univ_nonempty (by simpa [ZMod.card] using hs)
  refine ⟨_,hc,?_⟩
  intro u hu hi hj
  obtain ⟨hi,he⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_compl.mp hi (Finset.mem_image.mpr
    ⟨u,Finset.mem_filter.mpr ⟨hu,he.trans (Finset.mem_filter.mp hj).2.symm⟩,rfl⟩)

variable {q w : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)

def reads (f : StoredView g n p → Bool) (A : Pairs n) : Prop :=
  ∀ a : Flags n, (∀ u ∈ A, a u = false) → ∀ x, f (publicMap g p (whole n) a x) = f x

theorem wire {f : StoredView g n p → Bool} (hf : f ∈ stored g p n w) :
    ∃ A : Pairs n, A.card ≤ 1 ∧ reads g p f A := by
  obtain ⟨_,⟨i,rfl⟩,rfl⟩ := hf
  let j := i.2.1
  let A : Pairs n := match tag g p (whole n) j with
    | none => ∅
    | some (u,_) => {u}
  refine ⟨A,?_,?_⟩
  · unfold A
    split <;> simp
  intro a ha x
  have he : desc g p (whole n) a i.2.1 = none := by
    change desc g p (whole n) a j = none
    cases h : tag g p (whole n) j with
    | none => simp [desc,h]
    | some v =>
      obtain ⟨u,z⟩ := v
      simp [desc,h,ha u (by simp [A,h])]
  simp only [Function.comp_apply,publicMap,readView_storeTranscript,bit,update,he,
    Flip.reflect,deltaRow,add_zero]
  rfl

theorem support {f : StoredView g n p → Bool} (hf : Builds (stored g p n w) {f} b) :
    ∃ A : Pairs n, A.card ≤ b+1 ∧ reads g p f A := by
  classical
  obtain ⟨V,hv,lv,dv⟩ := inputs_used hf {f} (by simp)
  choose! B hb hr using (fun v (h : v ∈ V) ↦ wire g p (w := w) (f := v) (hv h))
  refine ⟨V.biUnion B,?_,?_⟩
  · have hs := Finset.card_biUnion_le (s := V) (t := B)
    refine hs.trans ((Finset.sum_le_sum hb).trans ?_)
    simpa [add_comm] using lv
  intro a ha x
  refine dv _ _ (fun v h ↦ hr v h a ?_ x) f (by simp)
  exact fun u hu ↦ ha u (Finset.mem_biUnion.mpr ⟨v,h,hu⟩)

theorem unchanged_on {Y : Type} {f : StoredView g n p → Y} (A : Pairs n)
    (hr : ∀ a : Flags n, (∀ u ∈ A, a u = false) → ∀ x, f (publicMap g p (whole n) a x) = f x)
    (h : A.card + m*(m*d) ≤ m*n) :
    ∃ C : Check n d, ∀ t x, f (publicMap g p (whole n) (cut C t) x) = f x := by
  obtain ⟨S,hs,hi⟩ := independent (d := d) (m := m) A h
  let e := Interaction.layout hs
  refine ⟨internalCheck e,fun t ↦ hr _ ?_⟩
  intro u hu
  have he : (internalCheck e).edges u = false := by
    apply Bool.eq_false_iff.mpr
    intro hn
    obtain ⟨hl,hj⟩ := Bool.and_eq_true _ _ |>.mp
      (show block e (Half.pair u).1 && block e (Half.pair u).2 = true from hn)
    exact hi u hu (Layers.Paired.in_part hs _ hl) (Layers.Paired.in_part hs _ hj)
  simp [cut,select,he,Parity.emptyBits]

theorem secure_of_pairs {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (A : ∀ k, Pairs (dimension k))
    (hr : ∀ k a, (∀ u ∈ A k, a u = false) → ∀ x,
      D k (publicMap (native k) (publicSamples k) (whole (dimension k)) a x) = D k x)
    (h : ∀ᶠ k in Filter.atTop, ∃ m : ℕ, 0 < m ∧
      (A k).card + m*(m*r k) ≤ m*dimension k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨ε,hε,hu⟩ := Partial.uniform P hl
  refine negligible_of_eventuallyLE ?_ hε
  filter_upwards [h] with k hk
  obtain ⟨c,hc,hk⟩ := hk
  let _ : NeZero c := ⟨hc.ne'⟩
  obtain ⟨C,hC⟩ := unchanged_on _ _ (f := D k) (A k) (hr k) hk
  have hb := hu k _ (hd k) C.layout Parity.emptyBits C.edges C.complete
  have he (t : Bits (r k)) :
      (D k) ∘ publicMap (native k) (publicSamples k) (whole (dimension k)) (cut C t) =
        D k := by
    funext x
    exact hC t x
  have hr (t : Bits (r k)) :
      |response Parity.emptyBits C.edges (native k) (publicSamples k) C.layout (fresh k)
        (D k) t| =
      advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) := by
    unfold response
    rw [← show cut C t = select Parity.emptyBits C.edges (labels C.layout t) from rfl,he]
    rfl
  simp only [hr,Finset.expect_const,Finset.univ_nonempty] at hb
  exact ENNReal.ofReal_le_ofReal hb

theorem secure {r : ℕ → ℕ} (hl : Hard r) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (h : ∀ᶠ k in Filter.atTop, ∃ m : ℕ, 0 < m ∧
      P.eval k + 1 + m*(m*r k) ≤ m*dimension k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨f,hf,hadv⟩ := choose_observer D hd
  choose A ha hr using (fun k ↦ support _ _ (hf k))
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hadv k)) ?_
  refine secure_of_pairs hl _ (small_pure hf) A ?_ ?_
  · intro k a hu x
    simp only [Circuit.observe,hr k a hu x]
  filter_upwards [h] with k hk
  obtain ⟨c,hc,hk⟩ := hk
  exact ⟨c,hc,(Nat.add_le_add_right (ha k) _).trans hk⟩

theorem cubic_security (hl : Hard cubic) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hp : ∀ᶠ k in Filter.atTop, P.eval k < (k+1)^7) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  refine secure hl D hd ?_
  filter_upwards [hp] with k hk
  refine ⟨(k+1)^2,by positivity,?_⟩
  rw [← Flip.Original.size_eq]
  simp only [Flip.Original.size,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_ofNat,cubic]
  exact le_trans (Nat.add_le_add_right hk _) (le_of_eq (by ring))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Gates

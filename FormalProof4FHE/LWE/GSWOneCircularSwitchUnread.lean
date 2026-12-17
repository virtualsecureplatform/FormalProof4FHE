import FormalProof4FHE.LWE.GSWOneCircularSwitchGates
import FormalProof4FHE.LWE.GSWOneCircularSwitchLocal

/-! # Absorbing a changed body into an unread active mask entry -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Gates.Unread
open GSWSampling GSWStoredSecurityView GSWMixedStoredView Restriction Prediction Extrapolate
  Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters GSWSelfKey
  Owners.Combined Owners.Combined.Active

variable {n m d k b w t q : ℕ} [NeZero q]
abbrev Entries (n : ℕ) := Finset (Triangle.Index n × Fin n)

def rows (A : Entries n) (u : Triangle.Index n) : Groups n :=
  Finset.univ.filter fun i ↦ (u,i) ∈ A

def heavy (A : Entries n) (t : ℕ) : Pairs n :=
  Finset.univ.filter fun u ↦ t ≤ (rows A u).card

theorem count_heavy (A : Entries n) (t : ℕ) : (heavy A t).card * t ≤ A.card := by
  have he (u : Triangle.Index n) :
      (rows A u).card = (A.filter (fun z ↦ z.1 = u)).card := by
    refine Finset.card_bij (fun i _ ↦ (u,i)) ?_ ?_ ?_
    · intro i hi
      simp_all [rows]
    · simp
    · rintro ⟨v,i⟩ h
      simp [rows] at h ⊢
      grind
  calc
    _ = ∑ _ ∈ heavy A t, t := by simp
    _ ≤ ∑ u ∈ heavy A t, (rows A u).card :=
      Finset.sum_le_sum fun _ h ↦ (Finset.mem_filter.mp h).2
    _ ≤ ∑ u, (rows A u).card := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ = _ := by
      simpa only [he,Finset.sum_const,smul_eq_mul,mul_one] using
        (Finset.sum_fiberwise A Prod.fst (fun _ ↦ (1:ℕ)))

variable (g : GSWGadget.Parameters q) (p : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Mat" => Masks q n M

def visible (A : Entries n) (X Y : Raw) : Prop :=
  X.2 = Y.2 ∧ ∀ i j, (∀ u z, tag g p (whole n) j = some (u,z) → (u,i) ∈ A) →
    X.1 i j = Y.1 i j

def uses (f : StoredView g n p → Bool) (A : Entries n) : Prop :=
  ∀ X Y : Raw, visible g p A X Y → f (storeTranscript g X) = f (storeTranscript g Y)

theorem input {f : StoredView g n p → Bool} (hf : f ∈ stored g p n w) :
    ∃ A : Entries n, A.card ≤ 1 ∧ uses g p f A := by
  obtain ⟨_,⟨⟨i,j,l⟩,rfl⟩,rfl⟩ := hf
  cases i with
  | none =>
    refine ⟨∅,by simp,?_⟩
    intro X Y h
    simp [bit,readView_storeTranscript,h.1]
  | some i =>
    let A : Entries n := match tag g p (whole n) j with
      | none => ∅
      | some (u,_) => {(u,i)}
    refine ⟨A,?_,?_⟩
    · unfold A
      split <;> simp
    intro X Y h
    have he := h.2 i j (fun u z hz ↦ by simp [A,hz])
    simp [bit,readView_storeTranscript,he]

theorem footprint {f : StoredView g n p → Bool} (hf : Builds (stored g p n w) {f} b) :
    ∃ A : Entries n, A.card ≤ b+1 ∧ uses g p f A := by
  classical
  obtain ⟨V,hv,lv,dv⟩ := inputs_used hf {f} (by simp)
  choose! B hb hr using (fun v (h : v ∈ V) ↦ input g p (w := w) (f := v) (hv h))
  refine ⟨V.biUnion B,?_,?_⟩
  · refine (Finset.card_biUnion_le (s := V) (t := B)).trans ((Finset.sum_le_sum hb).trans ?_)
    simpa [add_comm] using lv
  intro X Y h
  refine dv _ _ (fun v hv ↦ hr v hv X Y ⟨h.1,?_⟩) f (by simp)
  exact fun i j hi ↦ h.2 i j fun u z hz ↦ Finset.mem_biUnion.mpr ⟨v,hv,hi u z hz⟩

variable {A : Entries n} {a : Flags n} {s : Bits n}
local notation "F" => (fun v ↦ gamePhase v g p (whole n) s)

theorem offset_exists (hs : ∀ u, u ∉ heavy A t → ¬ ones s ⊆ rows A u)
    (ha : ∀ u ∈ heavy A t, a u = false) :
    ∃ T : Mat, vecMul (binaryEmbed s) T = F a - F Parity.emptyBits ∧
      ∀ i j, (∀ u z, tag g p (whole n) j = some (u,z) → (u,i) ∈ A) → T i j = 0 := by
  let δ := F a - F Parity.emptyBits
  have h (j : Fin M) : ∃ v : Fin n → ZMod q, dotProduct (binaryEmbed s) v = δ j ∧
      ∀ i, (∀ u z, tag g p (whole n) j = some (u,z) → (u,i) ∈ A) → v i = 0 := by
    by_cases hz : δ j = 0
    · exact ⟨0,by simp [hz]⟩
    cases hj : tag g p (whole n) j with
    | none => simp [δ,gamePhase,Switch.read,hj] at hz
    | some v =>
      obtain ⟨u,z⟩ := v
      have hn : u ∉ heavy A t := by
        intro hu
        simp [δ,gamePhase,Switch.read,hj,products,ha u hu,Parity.emptyBits] at hz
      obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp (hs u hn)
      have hi' : s i = true := (Finset.mem_filter.mp hi).2
      refine ⟨fun r ↦ if r = i then δ j else 0,?_,?_⟩
      · simp [dotProduct,mul_ite,binaryEmbed,hi']
      intro r hr
      have hr' : r ≠ i := by
        rintro rfl
        exact ho (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hr u z rfl⟩)
      simp [hr']
  choose v hv hv' using h
  exact ⟨fun i j ↦ v j i,funext hv,fun i j ↦ hv' j i⟩

theorem identical {f : StoredView g n p → Bool} (hf : uses g p f A)
    (hs : ∀ u, u ∉ heavy A t → ¬ ones s ⊆ rows A u) (ha : ∀ u ∈ heavy A t, a u = false)
    (χ : ProbComp (ZMod q)) (X : Raw) :
    score (Twin.fixed χ M s)
      (onHalf g p (fun x ↦ pure (f x)) (whole n) (pad (whole n) (0,F a) + X)) =
    score (Twin.fixed χ M s)
      (onHalf g p (fun x ↦ pure (f x)) (whole n) (pad (whole n) (0,F Parity.emptyBits) + X)) := by
  obtain ⟨T,ht,hv⟩ := offset_exists g p hs ha
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Twin.fixed,bind_assoc,pure_bind]
  let e := Equiv.addRight T
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross e e.bijective]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun noise ↦ ?_
  simp only [onHalf,Fixed.shifted,liftObserver,pad_id,e]
  congr 2
  apply hf
  constructor
  · change vecMul (binaryEmbed s) B + noise + (F a + X.2) =
      vecMul (binaryEmbed s) (B + T) + noise + (F Parity.emptyBits + X.2)
    rw [vecMul_add,ht]
    abel
  · intro i j h
    change B i j + (0 + X.1 i j) = B i j + T i j + (0 + X.1 i j)
    rw [hv i j h,add_zero]

theorem response_eq {f : StoredView g n p → Bool} (hf : uses g p f A)
    (hs : ∀ u, u ∉ heavy A t → ¬ ones s ⊆ rows A u) (ha : ∀ u ∈ heavy A t, a u = false)
    (χ : ProbComp (ZMod q)) (i : Bits (n-n)) (B : Masks q (n-n) M) :
    Switch.response a g p (whole n) χ (fun x ↦ pure (f x)) Parity.emptyBits s i B =
      Switch.response Parity.emptyBits g p (whole n) χ (fun x ↦ pure (f x)) Parity.emptyBits s i B := by
  simp only [Switch.response,noop]
  rw [identical g p hf hs ha χ (exterior g p (whole n) i B)]

theorem conditional_eq {f : Key k → Bool} {S : Entries (dimension k)}
    (hf : uses (native k) (publicSamples k) f S)
    {r : Bits (dimension k)} (hs : ∀ u, u ∉ heavy S t → ¬ ones r ⊆ rows S u)
    {v : Flags (dimension k)} (hv : ∀ u ∈ heavy S t, v u = false) :
    Active.conditional (k := k) (fun x ↦ pure (f x)) r v =
      Active.conditional (k := k) (fun x ↦ pure (f x)) r Parity.emptyBits := by
  unfold Active.conditional
  refine Finset.expect_congr rfl fun i _ ↦ Finset.expect_congr rfl fun B _ ↦ ?_
  exact response_eq (native k) (publicSamples k) hf hs hv (fresh k) i B

def minimum (k : ℕ) := dimension k - k

noncomputable def miss (R : Groups n) (s : Bits n) : ℝ :=
  if ones s ⊆ R then 1 else 0

theorem miss_bound (R : Groups n) (h : k ≤ n - R.card) :
    (𝔼 s, miss R s) ≤ (1/2:ℝ)^k := by
  let e : Equiv.Perm (Bits n) :=
    ⟨fun s i ↦ !(s i),fun s i ↦ !(s i),by intro s; funext; simp,by intro s; funext; simp⟩
  have he : (𝔼 s, miss R s) = 𝔼 s, (Energy.mark Rᶜ s)^2 := by
    refine Fintype.expect_equiv e _ _ fun s ↦ ?_
    have ho : ones (e s) = (ones s)ᶜ := by ext; simp [ones,e]
    have hi : Rᶜ ⊆ (ones s)ᶜ ↔ ones s ⊆ R := by
      simp only [Finset.subset_iff,Finset.mem_compl]
      exact forall_congr' fun _ ↦ not_imp_not
    simp only [miss,Energy.mark,ho,hi]
    split <;> simp
  rw [he]
  have hh : k ≤ Rᶜ.card := by simpa [Finset.card_compl] using h
  refine le_trans ?_ (pow_le_pow_of_le_one (by norm_num) (by norm_num : (1/2:ℝ) ≤ 1) hh)
  rw [one_div,inv_pow,← one_div,le_div_iff₀ (by positivity),mul_comm,Energy.probability]

noncomputable def failure (S : Entries (dimension k)) (s : Bits (dimension k)) :=
  ∑ u ∈ (heavy S (minimum k))ᶜ, miss (rows S u) s

noncomputable def loss (k : ℕ) := ((dimension k : ℕ) : ℝ)^2 * (1/2)^k

theorem failure_bound (S : Entries (dimension k)) :
    (𝔼 s, failure S s) ≤ loss k := by
  unfold failure
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ ∈ (heavy S (minimum k))ᶜ, (1/2:ℝ)^k := by
      refine Finset.sum_le_sum fun u hu ↦ miss_bound _ ?_
      have hlt : ¬ dimension k - k ≤ (rows S u).card := fun he ↦
        Finset.mem_compl.mp hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩)
      omega
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have h := Finset.card_le_univ (heavy S (minimum k))ᶜ
      simp only [Triangle.Index,Fintype.card_fin] at h
      exact_mod_cast h.trans (Nat.choose_le_pow _ _)

theorem negligible_loss : negligible (fun k ↦ ENNReal.ofReal (loss k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
    (Flip.Original.size^2))
  intro k
  rw [Polynomial.eval_pow,Flip.Original.size_eq,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _),Nat.cast_pow]
  exact le_rfl

theorem typical_bound {f : Key k → Bool} {S : Entries (dimension k)}
    (hf : uses (native k) (publicSamples k) f S)
    (a : Flags (dimension k)) (ha : ∀ u ∈ heavy S (minimum k), a u = false) :
    |typical (k := k) (fun x ↦ pure (f x)) Parity.emptyBits| ≤
      loss k + 𝔼 r, |Active.conditional (k := k) (fun x ↦ pure (f x)) r a| := by
  let D : ViewObserver k := fun x ↦ pure (f x)
  refine le_trans ?_ (add_le_add (failure_bound S) le_rfl)
  rw [← Finset.expect_add_distrib]
  unfold typical
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun r _ ↦ ?_)
  have hn (u : Triangle.Index (dimension k)) : 0 ≤ miss (rows S u) r := by
    unfold miss
    split <;> norm_num
  by_cases hs : ∀ u, u ∉ heavy S (minimum k) → ¬ ones r ⊆ rows S u
  · rw [conditional_eq hf hs ha]
    have h0 : 0 ≤ failure S r := Finset.sum_nonneg fun u _ ↦ hn u
    split
    · rw [abs_zero]; exact add_nonneg h0 (abs_nonneg _)
    · exact le_add_of_nonneg_left h0
  push Not at hs
  obtain ⟨u,hu,hr⟩ := hs
  have h1 : 1 ≤ failure S r := by
    refine le_trans (b := miss (rows S u) r) (by simp [miss,hr]) ?_
    exact Finset.single_le_sum (fun v _ ↦ hn v) (Finset.mem_compl.mpr hu)
  refine le_trans ?_ (le_add_of_le_of_nonneg h1 (abs_nonneg _))
  split
  · simp
  · exact Active.bounded D r _

theorem block_exists (S : Entries (dimension k))
    (hs : S.card ≤ (k+1)^7 * minimum k) :
    ∃ e : LayoutAt cubic k, ∀ y : Bits (cubic k), ∀ u ∈ heavy S (minimum k),
      cut (internalCheck e) y u = false := by
  have ht : 0 < minimum k := by
    rw [minimum,size_eq]
    have := Nat.le_self_pow (by decide : 5 ≠ 0) (k+1)
    omega
  have hh : (heavy S (minimum k)).card ≤ (k+1)^7 :=
    le_of_mul_le_mul_right ((count_heavy S _).trans hs) ht
  let _ : NeZero ((k+1)^2) := ⟨by positivity⟩
  obtain ⟨J,hj,hi⟩ := independent (d := cubic k) (m := (k+1)^2) (heavy S (minimum k)) (by
    conv_rhs => rw [size_eq]
    rw [cubic]
    exact le_trans (Nat.add_le_add_right hh _) (le_of_eq (by ring)))
  let e := Interaction.layout hj
  refine ⟨e,?_⟩
  intro y u hu
  have he : (internalCheck e).edges u = false := by
    apply Bool.eq_false_iff.mpr
    intro hn
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp
      (show block e (Half.pair u).1 && block e (Half.pair u).2 = true from hn)
    exact hi u hu (Layers.Paired.in_part hj _ hl) (Layers.Paired.in_part hj _ hr)
  simp [cut,select,he,Parity.emptyBits]

theorem security_of_block (hl : Hard cubic) {P : Polynomial ℕ}
    (f : ∀ k, Key k → Bool) (hf : Circuit.Gates f P)
    (hp : ∀ᶠ k in Filter.atTop, ∃ S : Entries (dimension k),
      uses (native k) (publicSamples k) (f k) S ∧
      ∃ e : LayoutAt cubic k, ∀ y : Bits (cubic k), ∀ u ∈ heavy S (minimum k),
        cut (internalCheck e) y u = false) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (Circuit.observe f k))) := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add Active.small
    (negligible_ofReal_add negligible_loss hε))
  filter_upwards [hp,Filter.eventually_ge_atTop 1] with k hpk hk
  obtain ⟨S,hread,e,he⟩ := hpk
  let L := Circuit.observe f k
  have hb : (𝔼 y : Bits (cubic k), 𝔼 r,
      |Active.conditional L r (cut (internalCheck e) y)|) ≤ ε k := by
    refine Energy.Local.randomized L e ?_ Parity.emptyBits
    intro x T
    exact hu k _ (small_pure hf k) e (fun _ ↦ x) (fun _ ↦ T) (fun _ ↦ ⟨0,by simp⟩)
  apply ENNReal.ofReal_le_ofReal
  rw [← Layers.origin_sum,Layers.Paired.origin_value]
  refine (abs_sub_abs_le_abs_sub _ _ |>.trans (Active.close hk L Parity.emptyBits) |>
    sub_le_iff_le_add.mp).trans (add_le_add le_rfl ?_)
  refine le_trans ?_ (add_le_add le_rfl hb)
  rw [← Finset.expect_const (s := (Finset.univ : Finset (Bits (cubic k))))
    Finset.univ_nonempty (loss k),← Finset.expect_add_distrib]
  exact Finset.le_expect Finset.univ_nonempty fun y _ ↦ typical_bound hread _ (he y)

theorem security (hl : Hard cubic) {P : Polynomial ℕ}
    (D : ∀ k, ViewObserver k) (hd : Small D P)
    (hp : ∀ᶠ k in Filter.atTop, P.eval k < (k+1)^7 * minimum k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨f,hf,hadv⟩ := choose_observer D hd
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hadv k)) ?_
  apply security_of_block hl f hf
  filter_upwards [hp] with k hpk
  obtain ⟨S,hs,hread⟩ := footprint _ _ (hf k)
  exact ⟨S,hread,block_exists S (hs.trans hpk)⟩

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Partial.Graph.Gates.Unread

import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverDecode

/-! # From one fixed-pair circuit to the complete stored-key helper plan -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Plan
open GSWSampling GSWQuadraticPreimageGSW GSWGadget
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

variable {X Y : Type} {S : Signals X} {T : Signals Y} {q n r w a b m : ℕ}
local notation "Raw" => BatchTranscript (ZMod q) n r

def costed (S : Signals X) (w : ℕ) (F : X → Product.Term q n) (a : ℕ) : Prop :=
  (∀ i, Has S w (fun x ↦ (F x).1 i) a) ∧ Has S w (fun x ↦ (F x).2) a

theorem rewire {f : Y → ZMod q} (h : Has T w f a) {u : X → Y} (hu : pull u T ⊆ S) :
    Has S w (fun x ↦ f (u x)) a := by
  have ht := Builds.series (.wires hu) (h.subst u)
  unfold pull wires at ht
  rw [← Set.range_comp,zero_add] at ht
  exact ht

theorem permute (σ : Equiv.Perm (Fin n)) :
    pull (Pair.act σ) (batch q n r w) ⊆ batch q n r w := by
  rintro _ ⟨_,⟨⟨_|i,j,u⟩,rfl⟩,rfl⟩
  · exact ⟨(none,j,u),rfl⟩
  · exact ⟨(some (σ i),j,u),rfl⟩

theorem reorder (u v : Fin n) {F : Pair.Solver q n r}
    (h : costed (batch q n r w) w F a) (i j : Fin n) :
    costed (batch q n r w) w (fun x ↦ WeakCompiler.ordered u v F x i j) a := by
  let σ := Pair.move u v (min i j) (max i j)
  exact ⟨fun l ↦ rewire (h.1 (σ.symm l)) (permute σ),rewire h.2 (permute σ)⟩

theorem zero_term : costed S w (fun _ ↦ (0 : Product.Term q n)) a :=
  ⟨fun _ ↦ (constant 0).budget (Nat.zero_le _),(constant 0).budget (Nat.zero_le _)⟩

variable [NeZero q]

theorem compiler (hq : q = 2^w) (g : Parameters q) (p cut : ℕ) (u v : Fin n)
    {F : Pair.Solver q n r} (h : costed (batch q n r w) w F a) :
    BatchSize (batch q n r w) w (Product.compiler g p cut (WeakCompiler.ordered u v F))
      (a+scaleCost w+adder w) := by
  have ht (j : Fin (errorCount g n p)) : costed (batch q n r w) w
      (fun x ↦ Product.term g p cut (WeakCompiler.ordered u v F) x j) (a+scaleCost w) := by
    refine Fin.addCases (m := p) (n := columns g n) (fun _ ↦ ?_) (fun c ↦ ?_) j
    · simp only [Product.term,Fin.addCases_left]
      exact zero_term
    simp only [Product.term,Fin.addCases_right,Product.control]
    cases (fullLayout g n).coordinate c with
    | none => exact zero_term
    | some i =>
      by_cases hi : i = encryptedIndex g c
      · simp only [hi,ite_true]
        exact zero_term
      simp only [hi,ite_false,Product.amplify]
      split
      · exact zero_term
      have hh := reorder u v h (encryptedIndex g c) i
      exact ⟨fun l ↦ times hq (hh.1 l) _,times hq hh.2 _⟩
  constructor
  · intro i j
    exact (plus hq (constant (Layout.affine g n p i j)) ((ht j).1 i)).budget (by omega)
  · intro j
    exact (ht j).2.budget (by omega)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def extra : Polynomial ℕ :=
  let w := (Polynomial.X + 1)^2
  let u := w*(4*w+2)
  w*(2*u)+u

variable {rows : ℕ → ℕ}

def PairSize (H : ∀ k, Algorithm k (rows k)) : Prop :=
  ∃ A : Polynomial ℕ, ∀ᶠ k in Filter.atTop,
    costed (batch (modulus k) (dimension k) (rows k) (width k)) (width k) (H k) (A.eval k)

theorem plan_size {H : ∀ k, Algorithm k (rows k)} (h : PairSize (rows := rows) H) :
    PlanSize (rows := rows) (IntervalCover.plan H) := by
  obtain ⟨A,hA⟩ := h
  refine ⟨A+extra,?_⟩
  filter_upwards [hA] with k hk
  simp only [extra,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,← add_assoc]
  exact compiler (show modulus k = 2^width k by unfold modulus; rfl)
    (native k) (publicSamples k) (levelAt k) (first k) (second k) hk

theorem circular_of_pair {H : ∀ k, Algorithm k (rows k)} (O : ∀ k, ViewObserver k)
    {B : Polynomial ℕ} (hl : HardAt rows) (hd : Small O B)
    (he : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * (error H k).toReal ≤ 2)
    (hc : PairSize (rows := rows) H) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Decode.circular_of_plan O hl hd (IntervalCover.plan H) _
    (sufficient_of_pair H he) (plan_size hc)

section Selection
variable (F : Fin m → X → Prop) [∀ i, DecidablePred (F i)]

def pool (x : X) := Finset.univ.filter fun i ↦ F i x

def chosen (i : Fin m) (x : X) :=
  decide (F i x) && decide (∀ j, F j x → i ≤ j)

theorem selected (h : ∀ i, Builds S {fun x ↦ decide (F i x)} b) (i : Fin m) :
    Builds S {chosen F i} (b+m*(b+1+1)+1) := by
  have ht (j : Fin m) : Builds S {fun x ↦ decide (F j x → i ≤ j)} (b+1) := by
    have he (x : X) : decide (F j x → i ≤ j) =
        ((!decide (F j x)) || decide (i ≤ j)) := by
      by_cases hx : F j x <;> simp [hx]
    simp only [he]
    exact combine (h j) (.constant _ (decide (i ≤ j))) (fun y z ↦ !y || z)
  have hv := Gates.Validation.every (fun j x ↦ F j x → i ≤ j) ht
  rw [Fintype.card_fin] at hv
  convert combine (h i) hv (· && ·) using 2
  funext x
  unfold chosen
  congr 2

theorem chosen_iff (x : X) (h : (pool F x).Nonempty) (i : Fin m) :
    chosen F i x = true ↔ i = (pool F x).min' h := by
  simp only [chosen,Bool.and_eq_true,decide_eq_true_eq]
  have he (l : Fin m) : l ∈ pool F x ↔ F l x := by simp [pool]
  constructor
  · rintro ⟨hi,hl⟩
    exact le_antisymm (hl _ ((he _).mp (Finset.min'_mem _ _)))
      (Finset.min'_le _ _ ((he _).mpr hi))
  · rintro rfl
    exact ⟨(he _).mp (Finset.min'_mem _ _),fun j hj ↦ Finset.min'_le _ _ ((he j).mpr hj)⟩

def selectCost (m w a b : ℕ) :=
  m * (w*(b+m*(b+1+1)+1+a+1) + adder w)

omit [NeZero q] in
theorem choose_word (hq : q = 2^w) (G : Fin m → X → ZMod q)
    (hf : ∀ i, Builds S {fun x ↦ decide (F i x)} b)
    (hg : ∀ i, Has S w (G i) a) :
    Has S w (fun x ↦ if h : (pool F x).Nonempty then G ((pool F x).min' h) x else 0)
      (selectCost m w a b) := by
  have he (x : X) : (if h : (pool F x).Nonempty then G ((pool F x).min' h) x else 0) =
      ∑ i, if chosen F i x then G i x else 0 := by
    split
    next h => simp [chosen_iff F x h]
    next h =>
      have hn (i : Fin m) : ¬ F i x := fun hi ↦ h ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
      simp [chosen,hn]
  simp only [he]
  have ht := Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.sum hq _
    (fun i ↦ Gates.Validation.select (selected F hf i) (hg i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at ht
  exact ht

omit [NeZero q] in
theorem choose_term (hq : q = 2^w) (G : Fin m → X → Product.Term q n)
    (hf : ∀ i, Builds S {fun x ↦ decide (F i x)} b)
    (hg : ∀ i, costed S w (G i) a) :
    costed S w (fun x ↦ if h : (pool F x).Nonempty then G ((pool F x).min' h) x else 0)
      (selectCost m w a b) := by
  constructor
  · intro j
    have ht := choose_word F hq (fun i x ↦ (G i x).1 j) hf (fun i ↦ (hg i).1 j)
    simp only [apply_dite (fun u : Product.Term q n ↦ u.1 j)]
    exact ht
  · have ht := choose_word F hq (fun i x ↦ (G i x).2) hf (fun i ↦ (hg i).2)
    simp only [apply_dite Prod.snd]
    exact ht

end Selection

section Trials

def src (k r : ℕ) := batch (modulus k) (dimension k) r (width k)

theorem slice_wires (k r m : ℕ) (i : Fin m) :
    pull (slice (r := fun _ ↦ r) k m · i) (src k r) ⊆ src k (m*r) := by
  rintro _ ⟨_,⟨⟨l,j,u⟩,rfl⟩,rfl⟩
  exact ⟨(l,finProdFinEquiv (i,j),u),by cases l <;> rfl⟩

variable (F : ∀ k, Fraction.Masks k (rows k) → Prop) [∀ k, DecidablePred (F k)]
    (G : ∀ k, Algorithm k (rows k)) (P : Polynomial ℕ)

def CheckSize : Prop :=
  ∃ B : Polynomial ℕ, ∀ᶠ k in Filter.atTop,
    Builds (src k (rows k)) {fun x ↦ decide (F k x.1)} (B.eval k)

theorem trial (k : ℕ)
    (hf : Builds (src k (rows k)) {fun x ↦ decide (F k x.1)} b)
    (hg : costed (src k (rows k)) (width k) (G k) a) :
    costed (src k (trials P k * rows k)) (width k) (Trial.solve F G P k)
      (selectCost (trials P k) (width k) a b) := by
  let Y := BatchTranscript (ZMod (modulus k)) (dimension k) (trials P k * rows k)
  let L := fun i (x : Y) ↦ slice (r := rows) k (trials P k) x i
  have hw (i) : pull (L i) (src k (rows k)) ⊆ src k (trials P k * rows k) :=
    slice_wires k (rows k) _ i
  refine choose_term (fun i (x : Y) ↦ F k (L i x).1)
    (show modulus k = 2^width k by unfold modulus; rfl) (fun i x ↦ G k (L i x)) ?_ ?_
  · intro i
    have ht := Builds.series (.wires (hw i)) (hf.subst (L i))
    rw [zero_add] at ht
    simpa only [pull,Set.image_singleton,Function.comp_def] using ht
  · exact fun i ↦ ⟨fun l ↦ rewire (hg.1 l) (hw i),rewire hg.2 (hw i)⟩

noncomputable def trialPoly (A B : Polynomial ℕ) :=
  let m := Tangent.Clique.Direct.Flip.Original.size ^ 2 * P
  let w := (Polynomial.X + 1)^2
  m * (w*(B+m*(B+1+1)+1+A+1) + w*(4*w+2))

theorem trials_size (hf : CheckSize (rows := rows) F) (hg : PairSize (rows := rows) G) :
    PairSize (rows := fun k ↦ trials P k * rows k) (Trial.solve F G P) := by
  obtain ⟨A,hA⟩ := hg
  obtain ⟨B,hB⟩ := hf
  refine ⟨trialPoly P A B,?_⟩
  filter_upwards [hA,hB] with k ha hb
  simp only [trialPoly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_X,
    Tangent.Clique.Direct.Flip.Original.size_eq]
  exact trial F G P k hb ha

end Trials

section Certificates

variable (H : ∀ k, Fraction.Masks k (rows k) → Fraction.Certificate (dimension k) (rows k))

def CertificateSize : Prop :=
  CheckSize (rows := rows) (passes H) ∧ PairSize (rows := rows) (Fraction.solve H)

theorem certificate_plan (P : Polynomial ℕ) (h : CertificateSize (rows := rows) H) :
    PlanSize (rows := fun k ↦ trials P k * rows k) (IntervalCover.plan
      (r := fun k ↦ trials P k * rows k) (IntervalCover.solve H P)) :=
  plan_size (trials_size (passes H) (Fraction.solve H) P h.1 h.2)

theorem circular_of_certificates (P : Polynomial ℕ) (O : ∀ k, ViewObserver k)
    {B : Polynomial ℕ} (hl : HardAt (fun k ↦ trials P k * rows k)) (hd : Small O B)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * passRate H k)
    (hc : CertificateSize (rows := rows) H) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  circular_of_pair O hl hd (pair_threshold H P hp)
    (trials_size (passes H) (Fraction.solve H) P hc.1 hc.2)

end Certificates

section Planted
open Tensor.Frame Tensor.Frame.Uniform Tensor.Frame.Systematic Tensor.Frame.Divisor
open Tensor.Frame.Target Tensor.Frame.Target.Planted

variable (P : Polynomial ℕ)
  (A : ∀ k, Target.Input (d k) (dimension k) (Tensor.widthPoly.eval k) →
    Proposal (dimension k) (Tensor.widthPoly.eval k))

noncomputable def certificateAt :=
  Tensor.Frame.compile (widthAt := Tensor.width)
      (countAt := fun k ↦ Tensor.width k * Tensor.width k) (Pivot.proposal (Tensor.Frame.Assemble.buildMatrix
        (searchAt (dimPoly+(dimPoly+Tensor.widthPoly)) (penalty P)
          (liftedAt (dimPoly+(dimPoly+Tensor.widthPoly)) (dimPoly+Planted.budget)
            (solverAt (dimPoly+Tensor.widthPoly) (dimPoly+Planted.budget) (proposalAt Tensor.widthPoly Planted.budget A)))
          (cap (dimPoly+(dimPoly+Tensor.widthPoly)) (dimPoly+Planted.budget)))))

set_option maxHeartbeats 600000 in
theorem circular (O : ∀ k, ViewObserver k) {B : Polynomial ℕ}
    (hl : HardAt Gates.helpers) (hd : Small O B)
    (hs : ∀ᶠ k in Filter.atTop, 2 ≤ ((P.eval k : ℕ) : ℝ) *
      Pr[= true | experiment (check (A k) (Planted.budget.eval k))].toReal)
    (hc : CertificateSize (rows := Tensor.width) (certificateAt P A)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (O k))) :=
  Decode.circular O P A hl hd hs (certificate_plan (certificateAt P A) 8 hc)

end Planted
end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover.Circuit.Gates.Plan

import FormalProof4FHE.LWE.GSWOneCircularReorderAffine
import FormalProof4FHE.LWE.GSWOneCircularMaskCellTriangle

/-! # Boolean circuits for modular linear forms in the table comparison -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open Reorder.Block.Fixed.Circuit

variable {X : Type} {q w : ℕ} {S : Signals X} {a b : ℕ}

def wires (w : ℕ) (f : X → ZMod q) : Signals X :=
  Set.range fun i : Fin w ↦ fun x ↦ (word w (f x)).getLsbD i.val

abbrev Has (S : Signals X) (w : ℕ) (f : X → ZMod q) (b : ℕ) :=
  Builds S (wires w f) b

def adder (w : ℕ) := w * (4*w + 2)

theorem constant (z : ZMod q) : Has S w (fun _ ↦ z) 0 := by
  simpa only [Fintype.card_fin,mul_zero] using! bank
    (fun i : Fin w ↦ fun _ : X ↦ (word w z).getLsbD i.val) (fun _ ↦ Builds.constant S _)

theorem carry_gate (f g : X → BitVec w)
    (hf : ∀ i < w, Builds S {fun x ↦ (f x).getLsbD i} 0)
    (hg : ∀ i < w, Builds S {fun x ↦ (g x).getLsbD i} 0)
    (i : ℕ) (hi : i ≤ w) :
    Builds S {fun x ↦ BitVec.carry i (f x) (g x) false} (4*i) := by
  induction i with
  | zero =>
    simp only [BitVec.carry_zero,mul_zero]
    exact .constant _ _
  | succ i ih =>
    have hb (p r t : Bool) : Bool.atLeastTwo p r t = ((p && r) || ((p || r) && t)) := by
      cases p <;> cases r <;> cases t <;> rfl
    simp only [BitVec.carry_succ,hb]
    exact .budget (combine (combine (hf i hi) (hg i hi) (· && ·))
      (combine (combine (hf i hi) (hg i hi) (· || ·)) (ih (by omega)) (· && ·))
      (· || ·)) (by omega)

theorem plus (hq : q = 2^w) {f g : X → ZMod q} (hf : Has S w f a) (hg : Has S w g b) :
    Has S w (fun x ↦ f x + g x) (a+b+adder w) := by
  let U := wires w f ∪ wires w g
  have h1 (i) (hi : i < w) : Builds U {fun x ↦ (word w (f x)).getLsbD i} 0 :=
    Reorder.Block.Fixed.Circuit.single (Or.inl ⟨⟨i,hi⟩,rfl⟩)
  have h2 (i) (hi : i < w) : Builds U {fun x ↦ (word w (g x)).getLsbD i} 0 :=
    Reorder.Block.Fixed.Circuit.single (Or.inr ⟨⟨i,hi⟩,rfl⟩)
  apply Builds.series (.parallel hf hg)
  unfold adder
  suffices h : ∀ i : Fin w, Builds U
      {fun x ↦ (word w (f x + g x)).getLsbD i.val} (4*w+2) by
    simpa only [Fintype.card_fin] using! bank _ h
  intro i
  simp only [word_add hq,BitVec.getLsbD_add i.isLt]
  exact .budget (combine (h1 i i.isLt)
    (combine (h2 i i.isLt) (carry_gate _ _ h1 h2 i i.isLt.le) (· ^^ ·))
    (· ^^ ·)) (by omega)

theorem twice (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a) :
    Has S w (fun x ↦ 2 * f x) (a+adder w) := by
  simp only [two_mul]
  have h : Has (wires w f) w f 0 := .wires Set.Subset.rfl
  simpa only [zero_add] using Builds.series hf (plus hq h h)

theorem times_nat (hq : q = 2^w) {f : X → ZMod q} (hf : Has S w f a)
    (t k : ℕ) (ht : t < 2^k) :
    Has S w (fun x ↦ (t : ZMod q) * f x) (a + k * (2 * adder w)) := by
  have h : Has (wires w f) w f 0 := .wires Set.Subset.rfl
  apply Builds.series hf
  induction k generalizing t with
  | zero =>
    simp only [pow_zero] at ht
    simp only [show t = 0 by omega,Nat.cast_zero,zero_mul]
    exact constant _
  | succ k ih =>
    rw [pow_succ] at ht
    have hd := twice hq (ih (t/2) (by omega))
    rcases Nat.mod_two_eq_zero_or_one t with ht|ht
    · have he : (t : ZMod q) = 2 * ((t/2 : ℕ) : ZMod q) := by
        simpa using congrArg (fun u : ℕ ↦ (u : ZMod q)) (show t = 2 * (t/2) by omega)
      simp only [he,mul_assoc]
      exact hd.budget (by rw [Nat.succ_mul k]; omega)
    · have he : (t : ZMod q) = 2 * ((t/2 : ℕ) : ZMod q) + 1 := by
        simpa using congrArg (fun u : ℕ ↦ (u : ZMod q)) (show t = 2 * (t/2) + 1 by omega)
      simp only [he,add_mul,one_mul,mul_assoc]
      exact (plus hq hd h).budget (by omega)

theorem times (hq : q = 2^w) [NeZero q] {f : X → ZMod q} (hf : Has S w f a)
    (z : ZMod q) : Has S w (fun x ↦ z * f x) (a+w*(2*adder w)) := by
  simpa only [ZMod.natCast_zmod_val] using times_nat hq hf z.val w (hq ▸ z.val_lt)

theorem sum (hq : q = 2^w) {I : Type} (f : I → X → ZMod q)
    (hf : ∀ i, Has S w (f i) a) (t : Finset I) :
    Has S w (fun x ↦ ∑ i ∈ t, f i x) (t.card * (a+adder w)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty,Finset.card_empty,zero_mul]
    exact constant _
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    exact (plus hq (hf i) ih).budget (by rw [Nat.succ_mul t.card]; omega)

def scaleCost (w : ℕ) := w * (2*adder w)

theorem negate (hq : q = 2^w) [NeZero q] {f : X → ZMod q} (hf : Has S w f a) :
    Has S w (fun x ↦ -f x) (a+scaleCost w) := by
  simpa only [neg_one_mul] using! times hq hf (-1)

variable {n m : ℕ}

structure BatchSize (S : Signals X) (w : ℕ)
    (F : X → BatchTranscript (ZMod q) n m) (a : ℕ) : Prop where
  mask : ∀ i j, Has S w (fun x ↦ (F x).1 i j) a
  body : ∀ j, Has S w (fun x ↦ (F x).2 j) a

theorem bundle {F : X → BatchTranscript (ZMod q) n m} (h : BatchSize S w F a) :
    Builds S (pull F (batch q n m w)) ((n+1)*m*w*a) := by
  have ht (i : Index n m w) : Builds S {bit i ∘ F} a := by
    rcases i with ⟨_|i,j,u⟩
    · have hw : {bit (none,j,u) ∘ F} ⊆ wires w (fun x ↦ (F x).2 j) :=
        Set.singleton_subset_iff.mpr ⟨u,rfl⟩
      simpa only [add_zero] using Builds.series (h.body j) (.wires hw)
    · have hw : {bit (some i,j,u) ∘ F} ⊆ wires w (fun x ↦ (F x).1 i j) :=
        Set.singleton_subset_iff.mpr ⟨u,rfl⟩
      simpa only [add_zero] using Builds.series (h.mask i j) (.wires hw)
  unfold pull batch
  rw [← Set.range_comp]
  simpa only [Index,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,mul_assoc,
    Function.comp_def] using! bank _ ht

theorem input : BatchSize (batch q n m w) w (fun x : BatchTranscript (ZMod q) n m ↦ x) 0 := by
  constructor
  · intro i j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨(some i,j,u),rfl⟩
  · intro j
    apply Builds.wires
    rintro _ ⟨u,rfl⟩
    exact ⟨(none,j,u),rfl⟩

open GSWSampling GSWQuadraticPreimageGSW GSWTranscriptCompiler Restriction
variable {d l r : ℕ} [NeZero q] (hq : q = 2^w)

omit [NeZero q] in
include hq in
theorem recycled {F : X → BatchTranscript (ZMod q) d r} (h : BatchSize S w F a)
    (t : Recycle.Coins r m) :
    BatchSize S w (fun x ↦ Recycle.recycle (F x) t) (r*(a+adder w)) := by
  constructor
  · intro i j
    have he (x : X) : (Recycle.recycle (F x) t).1 i j =
        ∑ k, if t j k then (F x).1 i k else 0 := by
      change (∑ k, if t j k then ((F x).1.transpose k) else 0) i = _
      rw [Finset.sum_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by cases t j k <;> rfl
    simp only [he]
    have ht (k : Fin r) : Has S w (fun x ↦ if t j k then (F x).1 i k else 0) a := by
      cases t j k
      · exact (constant _).budget (Nat.zero_le _)
      exact h.mask i k
    simpa only [Finset.card_univ,Fintype.card_fin] using! sum hq _ ht Finset.univ
  · intro j
    have ht (k : Fin r) : Has S w (fun x ↦ if t j k then (F x).2 k else 0) a := by
      cases t j k
      · exact (constant _).budget (Nat.zero_le _)
      exact h.body k
    simpa only [Finset.card_univ,Fintype.card_fin] using! sum hq _ ht Finset.univ

variable (e : Fin d ⊕ Fin l ≃ Fin n) (cut : ℕ) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "N" => d.choose 2
local notation "M" => errorCount g n p
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
variable {F : X → BatchTranscript (ZMod q) d (d.choose 2)}

def TermSize (S : Signals X) (w : ℕ) (e : Fin d ⊕ Fin l ≃ Fin n)
    (G : X → Product.Term q n) (a : ℕ) : Prop :=
  (∀ i, Has S w (fun x ↦ (G x).1 (e (.inl i))) a) ∧ Has S w (fun x ↦ (G x).2) a

omit [NeZero q] in
theorem empty_term : TermSize S w e (fun _ ↦ (0 : Product.Term q n)) a :=
  ⟨fun _ ↦ (constant 0).budget (Nat.zero_le _),(constant 0).budget (Nat.zero_le _)⟩

include hq in
theorem builder (hf : BatchSize S w F a) (u v : Fin n) :
    TermSize S w e (fun x ↦ Core.builder e (F x) 0 u v) (a+scaleCost w) := by
  unfold Core.builder
  cases e.symm u with
  | inr => exact empty_term e
  | inl i =>
    cases e.symm v with
    | inr => exact empty_term e
    | inl j =>
      by_cases ij : i = j
      · subst j
        simp only [Triangle.read,ne_eq,not_true_eq_false,dite_false]
        have hz : Core.raiseTerm e (0 : Product.Term q d) = 0 := by
          refine Prod.ext ?_ rfl
          funext k
          obtain ⟨b,rfl⟩ := e.surjective k
          cases b <;> simp [Core.raiseTerm,join]
        rw [hz]
        exact empty_term e
      simp only [Triangle.read,dite_true,ij,ne_eq,not_false_eq_true]
      constructor
      · intro k
        simp only [Core.raiseTerm,join,Equiv.coe_fn_mk,Equiv.symm_apply_apply,Sum.elim_inl]
        exact negate hq (hf.mask k _)
      exact (hf.body _).budget (Nat.le_add_right _ _)

include hq in
theorem amplify {G : X → Product.Term q n} (hg : TermSize S w e G a) (j : ℕ) :
    TermSize S w e (fun x ↦ Product.amplify cut j (G x)) (a+scaleCost w) := by
  unfold Product.amplify
  split
  · exact empty_term e
  exact ⟨fun i ↦ times hq (hg.1 i) _,times hq hg.2 _⟩

include hq in
theorem core (hf : BatchSize S w F a) :
    BatchSize S w (fun x ↦ Core.compiler e cut g p (F x)) (a+scaleCost w+scaleCost w) := by
  have h (j : Fin M) : TermSize S w e (fun x ↦ Core.term e (F x) cut g p j)
      (a+scaleCost w+scaleCost w) := by
    refine Fin.addCases (m := p) (n := columns g n) (fun u ↦ ?_) (fun u ↦ ?_) j
    · simp only [Core.term,Product.term,Fin.addCases_left]
      exact empty_term e
    simp only [Core.term,Product.term,Fin.addCases_right,Product.control]
    cases (fullLayout g n).coordinate u with
    | none => exact empty_term e
    | some i =>
      by_cases hi : i = encryptedIndex g u
      · simp only [hi,ite_true]
        exact empty_term e
      simp only [hi,ite_false]
      exact amplify hq e cut (builder hq e hf _ _) _
  exact ⟨fun i j ↦ (h j).1 i,fun j ↦ (h j).2⟩

local notation "Raw" => BatchTranscript (ZMod q) d M
local notation "C" => Core.compiler e cut g p

def costPerWord (w r a : ℕ) :=
  r*(a+adder w) + (a+scaleCost w+scaleCost w+scaleCost w) + adder w

def assembled (t : Recycle.Coins N M) (Y : Tri) : Raw :=
  (GSWTranscriptCompiler.simulate C (Y,Recycle.recycle Y t)).2

include hq in
theorem assemble_size (hf : BatchSize S w F a) (t : Recycle.Coins N M) :
    BatchSize S w (fun x ↦ assembled e cut g p t (F x)) (costPerWord w N a) := by
  have hr := recycled hq hf t
  have hc := core hq e cut g p hf
  constructor
  · intro i j
    simp only [assembled,GSWTranscriptCompiler.simulate,sub_eq_add_neg]
    exact plus hq (hr.mask i j) (negate hq (hc.mask i j))
  · intro j
    exact (plus hq (hr.body j) (hc.body j)).budget (by unfold costPerWord; omega)

/-- Triangle recycling and injection before adding the fixed noise tape. -/
def combineSample (t : Recycle.Coins N M) (i : Fin M)
    (u : Recycle.Vec q d) (v : ZMod q) (Y : Tri) : Raw :=
  inject i u v (assembled e cut g p t Y)

include hq in
theorem sample_size (hf : BatchSize S w F a)
    {u : X → Recycle.Vec q d} {v : X → ZMod q}
    (hu : ∀ j, Has S w (fun x ↦ u x j) b) (hv : Has S w v b)
    (t : Recycle.Coins N M) (i : Fin M) :
    BatchSize S w (fun x ↦ combineSample e cut g p t i (u x) (v x) (F x))
      (costPerWord w N a + b + adder w) := by
  have hc := assemble_size hq e cut g p hf t
  constructor
  · intro j k
    have ha : Has S w (fun x ↦ column i (u x) j k) b := by
      by_cases h : k = i
      · simpa only [column,h,ite_true] using hu j
      simp only [column,h,ite_false]
      exact (constant _).budget (Nat.zero_le _)
    exact plus hq (hc.mask j k) ha
  · intro k
    have ha : Has S w (fun x ↦ unitAt i (v x) k) b := by
      by_cases h : k = i
      · simpa only [unitAt,h,ite_true] using hv
      simp only [unitAt,h,ite_false]
      exact (constant _).budget (Nat.zero_le _)
    exact plus hq (hc.body k) ha

open GSWStoredSecurityView
variable (E : Fin d ⊕ Fin (n-d) ≃ Fin n)

def countGates (n d m w a b : ℕ) :=
  (d+1)*m*w*(costPerWord w (d.choose 2) a + b + adder w) + (n+1)*m*w*w

include hq in
theorem stored_size (hf : BatchSize S w F a)
    {u : X → Recycle.Vec q d} {v : X → ZMod q}
    (hu : ∀ j, Has S w (fun x ↦ u x j) b) (hv : Has S w v b)
    (t : Recycle.Coins N M) (i : Fin M) (z : BatchTranscript (ZMod q) n M) :
    Builds S (pull (fun x ↦ storeTranscript g
      (Reorder.Block.Fixed.pad E (combineSample E cut g p t i (u x) (v x) (F x)) + z))
        (stored g p n w)) (countGates n d M w a b) := by
  let H := fun x ↦ combineSample E cut g p t i (u x) (v x) (F x)
  have ha := bundle (sample_size hq E cut g p hf hu hv t i)
  have hb := (prep_size g p E hq (id : Fin M → Fin M) z).subst H
  have he (x : X) : prepare g p E id z (H x) =
      storeTranscript g (Reorder.Block.Fixed.pad E (H x) + z) := by
    apply congrArg (storeTranscript g)
    apply Prod.ext
    · ext r j
      change Sum.elim (fun i ↦ (H x).1 i j) (fun _ ↦ 0) (E.symm r) + z.1 r j =
        Sum.elim (H x).1 (0 : Masks q (n-d) M) (E.symm r) j + z.1 r j
      cases E.symm r <;> rfl
    · rfl
  have het : pull H (pull (prepare g p E id z) (stored g p n w)) =
      pull (fun x ↦ storeTranscript g (Reorder.Block.Fixed.pad E (H x) + z)) (stored g p n w) := by
    unfold pull
    rw [Set.image_image]
    simp only [Function.comp_def,he]
  rw [het] at hb
  exact .series ha hb

/-- The same circuit handles arbitrary public translations of every table column. -/
def select (j : Fin N → Fin m) (L : Tri) (x : BatchTranscript (ZMod q) d m) : Tri :=
  (fun i k ↦ x.1 i (j k) + L.1 i k, fun k ↦ x.2 (j k) + L.2 k)

omit [NeZero q] in
include hq in
theorem selected_size (j : Fin N → Fin m) (L : Tri) :
    BatchSize (batch q d m w) w (select j L) (adder w) := by
  have hi := input (q := q) (n := d) (m := m) (w := w)
  constructor
  · intro i k
    simpa only [zero_add] using! plus hq (hi.mask i (j k)) (constant (L.1 i k))
  · intro k
    simpa only [zero_add] using! plus hq (hi.body (j k)) (constant (L.2 k))

def view (j : Fin N → Fin m) (L : Tri) (c : Fin m) (t : Recycle.Coins N M)
    (i : Fin M) (z : BatchTranscript (ZMod q) n M) (x : BatchTranscript (ZMod q) d m) :=
  storeTranscript g (Reorder.Block.Fixed.pad E (combineSample E cut g p t i
    (fun k ↦ x.1 k c) (x.2 c) (select j L x)) + z)

include hq in
theorem view_size (j : Fin N → Fin m) (L : Tri) (c : Fin m) (t : Recycle.Coins N M)
    (i : Fin M) (z : BatchTranscript (ZMod q) n M) :
    Builds (batch q d m w) (pull (view cut g p E j L c t i z) (stored g p n w))
      (countGates n d M w (adder w) 0) := by
  have hi := input (q := q) (n := d) (m := m) (w := w)
  exact stored_size hq cut g p E (selected_size hq j L)
    (u := fun x k ↦ x.1 k c) (fun k ↦ hi.mask k c) (hi.body c) t i z

include hq in
theorem test_size (j : Fin N → Fin m) (L : Tri) (c : Fin m) (t : Recycle.Coins N M)
    (i : Fin M) (z : BatchTranscript (ZMod q) n M)
    (D : Observer g n p) (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q d m w) (D ∘ view cut g p E j L c t i z)
      (countGates n d M w (adder w) 0 + b) := by
  let f := view cut g p E j L c t i z
  have hm := IntervalCover.Circuit.randomized (pure () : ProbComp Unit)
    (fun _ ↦ f) D (fun _ ↦ view_size hq cut g p E j L c t i z) hd
  simpa only [pure_bind,Function.comp_def,f] using hm

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
noncomputable def gateBound : Polynomial ℕ :=
  let n := Flip.Original.size
  let m := rowPolynomial
  let w := (Polynomial.X+1)^2
  let u := w*(4*w+2)
  let v := w*(2*u)
  (n+1)*m*w*(n^2*(u+u)+(u+v+v+v)+u+0+u) + (n+1)*m*w*w

theorem polynomial (k : ℕ) (h : d ≤ dimension k) :
    countGates (dimension k) d (count k) (width k) (adder (width k)) 0 ≤ gateBound.eval k := by
  have ht := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left h 2)
  simp only [gateBound,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_ofNat,Polynomial.eval_one,Polynomial.eval_X,Polynomial.eval_zero,
    Flip.Original.size_eq,rowPolynomial_eval]
  unfold countGates costPerWord scaleCost adder width scale
  gcongr

variable {r : ℕ → ℕ} (P : Polynomial ℕ)

theorem uniform (h : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Mixture (stored (native k) (publicSamples k)
        (dimension k) (width k)) D (P.eval k) → ∀ (E : LayoutAt r k)
        (j : Fin ((r k).choose 2) → Fin (count k + count k))
        (L : BatchTranscript (ZMod (modulus k)) (r k) ((r k).choose 2))
        (c : Fin (count k + count k)) (t : Recycle.Coins ((r k).choose 2) (count k))
        (i : Fin (count k)) (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)),
        LearningWithErrors.realAdvantage (binary (r k) (count k + count k) (narrow k))
          (D ∘ view (cutoff k) (native k) (publicSamples k) E j L c t i z) ≤ ε k := by
  choose f hf hmax using maximum r (gateBound + P)
  refine ⟨_,hl (gateBound + P) f hf,?_⟩
  intro k D hd E j L c t i z
  have ht := test_size (show modulus k = 2^width k by unfold modulus width; rfl)
    (cutoff k) (native k) (publicSamples k) E j L c t i z D hd
  let B := binary (r k) (count k + count k) (narrow k)
  obtain ⟨v,hv,he⟩ := fix _ ht (LearningWithErrors.distr B) (LearningWithErrors.uniformDistr B)
  refine le_trans ?_ (hmax k v (hv.budget ?_))
  · rw [Reorder.Block.Fixed.Circuit.cost,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    exact he
  · rw [Polynomial.eval_add]
    exact Nat.add_le_add_right (polynomial k (h k)) _

open Extrapolate

theorem relocate (j : Fin N → Fin m) (L : Tri) (c : Fin m) (t : Recycle.Coins N M)
    (i : Fin M) (z : BatchTranscript (ZMod q) n M) (y : ZMod q) (hc : ∀ k, j k ≠ c)
    (x : BatchTranscript (ZMod q) d m) :
    view cut g p E j L c t i z (x + (0,unitAt c y)) =
      view cut g p E j L c t i (z + (0,unitAt i y)) x := by
  have he : select j L (x + (0,unitAt c y)) = select j L x := by
    apply Prod.ext
    · ext a b; simp [select]
    funext k
    simp [select,unitAt,hc k]
  have hu : unitAt i (x.2 c + y) = unitAt i (x.2 c) + unitAt i y := by
    funext k
    by_cases h : k = i <;> simp [unitAt,h]
  unfold view
  rw [he]
  apply congrArg (storeTranscript g)
  have hy : (x + (0,unitAt c y)).2 c = x.2 c + y := by simp [unitAt]
  simp only [combineSample,inject,hy,hu,Prod.fst_add,add_zero]
  apply Prod.ext
  · simp only [Reorder.Block.Fixed.pad,Prod.fst_add,add_zero]
  simp only [Reorder.Block.Fixed.pad,Prod.snd_add]
  abel

theorem uniform_cancel (j : Fin N → Fin m) (L : Tri) (c : Fin m) (t : Recycle.Coins N M)
    (i : Fin M) (z : BatchTranscript (ZMod q) n M) (y : ZMod q) (hc : ∀ k, j k ≠ c)
    (D : Observer g n p) (χ : ProbComp (ZMod q)) :
    score (LearningWithErrors.uniformDistr (binary d m χ)) (D ∘ view cut g p E j L c t i z) =
    score (LearningWithErrors.uniformDistr (binary d m χ))
      (D ∘ view cut g p E j L c t i (z + (0,unitAt i y))) := by
  have hu : LearningWithErrors.uniformDistr (binary d m χ) =
      ($ᵗ BatchTranscript (ZMod q) d m) :=
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _
  rw [hu]
  let V := Equiv.addRight ((0,unitAt c y) : BatchTranscript (ZMod q) d m)
  unfold score
  congr 1
  apply probOutput_congr rfl
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross V V.bijective]
  exact evalDist_bind_congr' _ fun x ↦ by
    simp only [Function.comp_def,show V x = x + (0,unitAt c y) from rfl,
      relocate cut g p E j L c t i z y hc]

theorem fixed_body (h : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (j : Fin ((r k).choose 2) → Fin (count k + count k))
        (L : BatchTranscript (ZMod (modulus k)) (r k) ((r k).choose 2))
        (c : Fin (count k + count k)) (t : Recycle.Coins ((r k).choose 2) (count k))
        (i : Fin (count k)) (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k))
        (y : ZMod (modulus k)), (∀ u, j u ≠ c) →
        let X := LearningWithErrors.distr (binary (r k) (count k + count k) (narrow k))
        let V := view (cutoff k) (native k) (publicSamples k) E j L c t i
        |score X (D ∘ V z) - score X (D ∘ V (z + (0,unitAt i y)))| ≤ ε k := by
  obtain ⟨ε,he,hb⟩ := uniform P h hl
  refine ⟨fun k ↦ ε k + ε k,negligible_ofReal_add he he,?_⟩
  intro k D hd E j L c t i z y hc X V
  let U := LearningWithErrors.uniformDistr (binary (r k) (count k + count k) (narrow k))
  have hv (a) : |score X (D ∘ V a) - score U (D ∘ V a)| ≤ ε k := by
    have ha := hb k D hd E j L c t i a
    rw [advantage_eq_boolDistAdvantage] at ha
    exact ha
  have hu : score U (D ∘ V z) = score U (D ∘ V (z + (0,unitAt i y))) :=
    uniform_cancel _ _ _ _ _ _ _ _ _ _ _ hc D _
  refine (abs_sub_le _ (score U (D ∘ V z)) _).trans (add_le_add (hv z) ?_)
  rw [hu,abs_sub_comm]
  exact hv _

open Prediction GSWMixedStoredView
open Interaction (Groups)

def offsetAt (b : Bits (n-d)) (B : Masks q (n-d) M) (U : Groups M)
    (y f : Recycle.Vec q M) : BatchTranscript (ZMod q) n M :=
  exterior g p E b B + MaskCell.shift g p U y + (0,f)

def staged (R rounds : ℕ) (j : Fin N → Fin m) (L : Tri) (c : Fin m)
    (i : Fin M) (b : Bits (n-d)) (B : Masks q (n-d) M)
    (U : Groups M) (y : Recycle.Vec q M) (v : ZMod q) (D : Observer g n p)
    (x : BatchTranscript (ZMod q) d m) :=
  TableGame.compile R rounds E cut g p i ((fun k ↦ x.1 k c),x.2 c,select j L x) >>=
    fun Y ↦ Block.read g p (MaskCell.test g p D U y) E b B (perturb g p i v Y)

theorem staged_eq (R rounds : ℕ) (j : Fin N → Fin m) (L : Tri) (c : Fin m)
    (i : Fin M) (b : Bits (n-d)) (B : Masks q (n-d) M)
    (U : Groups M) (y : Recycle.Vec q M) (v : ZMod q) (D : Observer g n p)
    (x : BatchTranscript (ZMod q) d m) :
    staged cut g p E R rounds j L c i b B U y v D x =
      (do
        let t ← $ᵗ Recycle.Coins N M
        let f ← ProbComp.sampleIID M (UniformInterval.sample q R rounds)
        D (view cut g p E j L c t i (offsetAt g p E b B U y f + (0,unitAt i (-v))) x)) := by
  simp only [staged,TableGame.compile,Recycle.generate,Recycle.assemble,NoiseFlooding.flood,
    map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  congr 1
  funext t
  congr 1
  funext f
  simp only [Block.read,liftObserver,MaskCell.test,readView_storeTranscript,← exterior_eq,
    view,offsetAt,combineSample,assembled,inject,perturb]
  apply congrArg D
  apply congrArg (storeTranscript g)
  apply Prod.ext
  · simp only [Reorder.Block.Fixed.pad,Prod.fst_add,add_zero,add_assoc]
  have hn : unitAt i (-v) = -unitAt i v := by
    funext u
    by_cases h : u = i <;> simp [unitAt,h]
  simp only [Reorder.Block.Fixed.pad,Prod.snd_add,hn]
  unfold unitAt
  abel
theorem mix_bound {α ι : Type} [Fintype ι] (X : ProbComp α) (coins : ProbComp ι)
    (K H : ι → α → ProbComp Bool) (b : ℝ)
    (h : ∀ i, |score X (K i) - score X (H i)| ≤ b) :
    |score X (fun x ↦ coins >>= fun i ↦ K i x) -
      score X (fun x ↦ coins >>= fun i ↦ H i x)| ≤ b := by
  unfold score
  rw [probOutput_bind_bind_swap X,probOutput_bind_bind_swap X]
  change |score coins (fun i ↦ X >>= K i) - score coins (fun i ↦ X >>= H i)| ≤ b
  rw [Reorder.Block.Fixed.expand,Reorder.Block.Fixed.expand,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul b,← Reorder.Block.Fixed.total coins,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (h i) ENNReal.toReal_nonneg

theorem staged_bound (h : ∀ k, r k ≤ dimension k) (hl : Hard r) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt r k)
        (j : Fin ((r k).choose 2) → Fin (count k + count k))
        (L : BatchTranscript (ZMod (modulus k)) (r k) ((r k).choose 2))
        (c : Fin (count k + count k)) (i : Fin (count k))
        (b : Bits (dimension k - r k)) (B : Masks (modulus k) (dimension k - r k) (count k))
        (U : Groups (count k)) (y : Recycle.Vec (modulus k) (count k))
        (v : ZMod (modulus k)), (∀ u, j u ≠ c) →
        let X := LearningWithErrors.distr (binary (r k) (count k + count k) (narrow k))
        let K := staged (cutoff k) (native k) (publicSamples k) E (wideRadius k) (retries k)
          j L c i b B U y
        |score X (K 0 D) - score X (K v D)| ≤ ε k := by
  obtain ⟨ε,he,hb⟩ := fixed_body P h hl
  refine ⟨ε,he,?_⟩
  intro k D hd E j L c i b B U y v hc X K
  have heq (t : ZMod (modulus k)) := funext (staged_eq (cutoff k) (native k) (publicSamples k) E
    (wideRadius k) (retries k) j L c i b B U y t D)
  dsimp only [K]
  rw [heq,heq v]
  apply mix_bound
  intro t
  apply mix_bound
  intro f
  have hz : unitAt i (-(0 : ZMod (modulus k))) = 0 := by ext; simp [unitAt]
  rw [hz,show ((0,0) : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) = 0 from rfl,
    add_zero]
  exact hb k D hd E j L c t i _ (-v) hc

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

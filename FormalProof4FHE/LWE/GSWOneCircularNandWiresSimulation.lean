import FormalProof4FHE.LWE.GSWOneCircularFreshNandReuse

/-! # Public circuit cost and error of a shared encrypted Boolean computation -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NandWires
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Worst.Padding
open TFHE.NoiseBounds
open FreeSet (aux rounds)
open OnePairPhase (Cost)
open FreshNand (Good nand Matches loss allowance patch applyGate)
open RefreshStep (Near liftBit value)
open PublicRefresh (row put)
open LevelResample (reroll)

/-! ## Making a computed row available to all subsequent gates -/

section

variable (k : ℕ)
local notation "Tr" => IntervalTriangle.Table k
local notation "w" => width (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Q₀" => Polynomial.eval k (IntervalCover.Circuit.Gates.Decode.queryPoly 0)

variable {S T : Signals (IntervalTriangle.Table k)}
local notation "Stamp" => IntervalTriangle.Table k → ZMod (modulus (FreeSet.index k))

def RowSize (S : Pool) (u : Map) (a : ℕ) :=
  (∀ i, Has S w (fun X ↦ (u X).1 i) a) ∧ Has S w (fun X ↦ (u X).2) a

theorem word {f : Stamp} {a b : ℕ} (h : Builds S T a)
    (hf : Has T w f b) : Has S w f (a+b) :=
  h.series hf

theorem chain {u : Map} {a b : ℕ} (h : Builds S T a)
    (hu : RowSize k T u b) : RowSize k S u (a+b) :=
  ⟨fun i ↦ word k h (hu.1 i),word k h hu.2⟩

theorem mono {u : Map} {a : ℕ} (h : S ⊆ T)
    (hu : RowSize k S u a) : RowSize k T u a := by
  simpa only [zero_add] using chain k (Builds.wires h) hu

theorem budget {u : Map} {a b : ℕ} (hu : RowSize k S u a) (h : a ≤ b) :
    RowSize k S u b :=
  ⟨fun i ↦ (hu.1 i).budget h,hu.2.budget h⟩

theorem read (c : Col) : RowSize k W (row k c) 0 := PublicRefresh.read_cost k c

theorem use_word {G : Tr → Tr} {a b : ℕ} (h : Builds S (pull G W) a)
    {f : Stamp} (hf : Has W w f b) : Has S w (fun X ↦ f (G X)) (a+b) := by
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! h.series (hf.subst G)

theorem use_row {G : Tr → Tr} {a b : ℕ} (h : Builds S (pull G W) a)
    {u : Map} (hu : RowSize k W u b) : RowSize k S (fun X ↦ u (G X)) (a+b) :=
  ⟨fun i ↦ use_word k h (hu.1 i),use_word k h hu.2⟩

theorem input_at (h : W ⊆ S) : BatchSize S w (fun X : Tr ↦ X) 0 := by
  have h₀ : BatchSize W w (fun X : Tr ↦ X) 0 := input
  exact ⟨fun i j ↦ (Builds.wires h).series (h₀.mask i j),
    fun j ↦ (Builds.wires h).series (h₀.body j)⟩

theorem supply (h : W ⊆ S) (c : Col) {u : Map} {a : ℕ} (hu : RowSize k S u a) :
    BatchSize S w (fun X ↦ put k c X (u X)) a := by
  constructor
  · intro i j
    by_cases hj : j = c
    · simpa only [put,Matrix.of_apply,ite_eq_left hj] using! hu.1 i
    simpa only [put,Matrix.of_apply,ite_eq_right hj] using!
      ((input_at k h).mask i j).budget (Nat.zero_le a)
  intro j
  by_cases hj : j = c
  · simpa only [put,ite_eq_left hj] using! hu.2
  simpa only [put,ite_eq_right hj] using! ((input_at k h).body j).budget (Nat.zero_le a)

/-- The new signal set retains every old wire, including the ordinary table. -/
theorem store (h : W ⊆ S) (c : Col) {u : Map} {a : ℕ} (hu : RowSize k S u a) :
    ∃ T, S ⊆ T ∧ Builds S T (Q₀ * a) ∧ RowSize k T u 0 := by
  let G := fun X ↦ put k c X (u X)
  let T := S ∪ pull G W
  have hg : Builds S (pull G W) (Q₀ * a) :=
    (bundle (supply k h c hu)).budget (OnePairPhase.work k a)
  refine ⟨T,Set.subset_union_left,?_,?_⟩
  · simpa only [zero_add] using (Builds.wires (Set.Subset.refl S)).parallel hg
  have hT : Builds T (pull G W) 0 := .wires Set.subset_union_right
  simpa only [G,PublicRefresh.read,zero_add] using use_row k hT (read k c)

end

/-! ## The polynomial cost of one resampled encrypted NAND -/

section

variable (k : ℕ)
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Col" => Fin (Nat.choose (aux k) 2)
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "Tape" => Recycle.Coins (Nat.choose (aux k) 2) (Nat.choose (aux k) 2) ×
  (Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k)))

variable {S T : Signals (IntervalTriangle.Table k)}

noncomputable def prepareCost :=
  OnePairPhase.size (LevelResample.overhead + LevelAverage.price)

noncomputable def gateCost (P : Polynomial ℕ) :=
  OnePairPhase.size (prepareCost + P)

theorem columns (a b : Col) {u v : Map} (hu : RowSize k S u 0) (hv : RowSize k S v 0) :
    BatchSize S w (fun X ↦ patch k a b (u X) (v X)) 0 := by
  constructor
  · intro i j
    by_cases ha : j = a
    · simpa only [patch,Matrix.of_apply,ite_eq_left ha] using! hu.1 i
    by_cases hb : j = b
    · simpa only [patch,Matrix.of_apply,ite_eq_right ha,ite_eq_left hb] using! hv.1 i
    simp only [patch,Matrix.of_apply,ite_eq_right ha,ite_eq_right hb]
    exact constant _
  intro j
  by_cases ha : j = a
  · simpa only [patch,ite_eq_left ha] using! hu.2
  by_cases hb : j = b
  · simpa only [patch,ite_eq_right ha,ite_eq_left hb] using! hv.2
  simp only [patch,ite_eq_right ha,ite_eq_right hb]
  exact constant _

theorem randomized (h : W ⊆ S) (tape₀ : Tape) :
    BatchSize S w (reroll k tape₀) (LevelResample.overhead.eval k) := by
  have ht := (Builds.wires h).series (LevelResample.batch k tape₀)
  have hu := input_at k (Set.Subset.refl W)
  constructor
  · intro i j
    simpa only [zero_add,add_zero] using! use_word k ht (hu.mask i j)
  intro j
  simpa only [zero_add,add_zero] using! use_word k ht (hu.body j)

theorem add_rows (h : W ⊆ S) (a b : Col) {u v : Map} (hu : RowSize k S u 0)
    (hv : RowSize k S v 0) (tape₀ : Tape) :
    Builds S (pull (fun X ↦ patch k a b (u X) (v X) + reroll k tape₀ X) W)
      (prepareCost.eval k) := by
  have hc := columns k a b hu hv
  have hr := randomized k h tape₀
  have hp : p = 2^w := by unfold modulus; rfl
  have hs : BatchSize S w (fun X ↦ patch k a b (u X) (v X) + reroll k tape₀ X)
      (LevelResample.overhead.eval k + adder w) := by
    constructor
    · intro i j
      simpa only [zero_add,Prod.fst_add,Matrix.add_apply] using!
        plus hp (hc.mask i j) (hr.mask i j)
    intro j
    simpa only [zero_add,Prod.snd_add,Pi.add_apply] using! plus hp (hc.body j) (hr.body j)
  rw [prepareCost,OnePairPhase.size,Polynomial.eval_mul,Polynomial.eval_add]
  exact (bundle hs).budget ((OnePairPhase.work k _).trans
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (LevelAverage.price_bound k) _)))

theorem gate (h : W ⊆ S) (a b : Col) (P : Polynomial ℕ)
    {V : Map} (hc : Cost k V (P.eval k))
    {u v : Map} (hu : RowSize k S u 0) (hv : RowSize k S v 0) (tape₀ : Tape) :
    ∃ T, S ⊆ T ∧ Builds S T ((gateCost P).eval k) ∧
      RowSize k T (applyGate k a b V u v tape₀) 0 := by
  have hb := use_row k (add_rows k h a b hu hv tape₀) (u := V) hc
  rw [gateCost,OnePairPhase.size,Polynomial.eval_mul,Polynomial.eval_add]
  exact store k h a hb

end

/-! ## Replacing arbitrary gates by a fixed number of NAND gates -/

section
variable {X : Type} {S T : Signals X} {a b c : ℕ}

inductive Nands {X : Type} : Signals X → Signals X → ℕ → Prop
  | wires {S T : Signals X} (h : T ⊆ S) : Nands S T 0
  | constant (S : Signals X) (b : Bool) : Nands S {fun _ ↦ b} 0
  | gate {S : Signals X} {f g : X → Bool} (hf : f ∈ S) (hg : g ∈ S) :
      Nands S {fun x ↦ nand (f x,g x)} 1
  | parallel {S T U : Signals X} {m n : ℕ} : Nands S T m → Nands S U n → Nands S (T ∪ U) (m+n)
  | series {S T U : Signals X} {m n : ℕ} : Nands S T m → Nands T U n → Nands S U (m+n)
  | budget {S T : Signals X} {m n : ℕ} : Nands S T m → m ≤ n → Nands S T n

theorem both {f g : X → Bool} (hf : Nands S {f} a) (hg : Nands S {g} b) :
    Nands S {fun x ↦ nand (f x,g x)} (a+b+1) :=
  (hf.parallel hg).series (.gate (Or.inl rfl) (Or.inr rfl))

theorem mux {f g h : X → Bool} (hf : f ∈ S)
    (hg : Nands S {g} b) (hh : Nands S {h} c) :
    Nands S {fun x ↦ if f x then g x else h x} (b+c+4) := by
  have hx : Nands S {f} 0 := .wires (Set.singleton_subset_iff.mpr hf)
  have ht := both (both hx hg) (both (both hx hx) hh)
  have he (r s u : Bool) :
      nand (nand (r,s),nand (nand (r,r),u)) = if r then s else u := by decide +revert
  simp only [he] at ht
  exact .budget ht (by omega)

theorem replace {f g : X → Bool} (hf : f ∈ S) (hg : g ∈ S)
    (h : Bool → Bool → Bool) : Nands S {fun x ↦ h (f x) (g x)} 12 := by
  have hu (b : Bool) : Nands S {fun x ↦ h b (g x)} 4 := by
    have he (x) : h b (g x) = if g x then h b true else h b false := by cases g x <;> rfl
    simp only [he]
    exact mux hg (.constant _ _) (.constant _ _)
  have he (x) : h (f x) (g x) = if f x then h true (g x) else h false (g x) := by
    cases f x <;> rfl
  simp only [he]
  exact mux hf (hu true) (hu false)

theorem compile (h : Builds S T a) : Nands S T (12*a) := by
  induction h with
  | wires h => exact .wires h
  | constant S b => exact .constant S b
  | gate hf hg g => exact replace hf hg g
  | parallel _ _ ih ij => rw [mul_add]; exact .parallel ih ij
  | series _ _ ih ij => rw [mul_add]; exact .series ih ij
  | budget _ he ih => exact .budget ih (Nat.mul_le_mul_left _ he)

end

/-! ## Simulation on a common event with additive error and public cost -/

section

variable (k : ℕ)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "Events" => Set (Bits (aux k) × IntervalTriangle.Table k)
local notation "Pool" => Signals (IntervalTriangle.Table k)
local notation "Statements" => Signals (Bits (aux k) × IntervalTriangle.Table k)

variable {S T : Signals (IntervalTriangle.Table k)}

variable {G H : Set (Bits (aux k) × IntervalTriangle.Table k)}
    {U U' : Signals (Bits (aux k) × IntervalTriangle.Table k)}

def Holds (S : Pool) (G : Events) (U : Statements) :=
  ∀ f ∈ U, ∃ u, RowSize k S u 0 ∧ Matches k G f u

theorem keep (ht : S ⊆ T) (hh : H ⊆ G) (hu : Holds k S G U) : Holds k T H U := by
  intro f hf
  obtain ⟨u,hs,hg⟩ := hu f hf
  exact ⟨u,mono k ht hs,FreshNand.restrict k hh hg⟩

theorem constant_holds (b : Bool) : Holds k S G {fun _ ↦ b} := by
  rintro _ rfl
  refine ⟨fun _ ↦ (0,liftBit p b),⟨fun i ↦ constant _,constant _⟩,?_⟩
  intro x _
  simp only [Good,Near,value,dotProduct_zero,sub_zero,sub_self]
  rw [← Nat.cast_zero]
  exact (centeredRepr_natCast_natAbs_le _).trans (Nat.zero_le _)

variable (a b : Fin (Nat.choose (aux k) 2)) (P : Polynomial ℕ)
    {V : IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
      ZMod (modulus (FreeSet.index k))}

theorem simulate (hab : a ≠ b) (hr : 3 ≤ rounds k) (hc : Cost k V (P.eval k))
    {r : ℕ} (h : Nands U U' r) (hs : W ⊆ S) (hu : Holds k S G U) :
    ∃ (T : Pool) (H : Events), S ⊆ T ∧ H ⊆ G ∧
      Builds S T (r * (gateCost P).eval k) ∧
      loss k H ≤ loss k G + (r:ℝ)*allowance k a b V ∧ Holds k T H U' := by
  induction h generalizing S G with
  | wires h =>
    rw [zero_mul]
    exact ⟨S,G,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,
      fun f hf ↦ hu f (h hf)⟩
  | constant _ y =>
    rw [zero_mul]
    exact ⟨S,G,Set.Subset.rfl,Set.Subset.rfl,.wires Set.Subset.rfl,by simp,constant_holds k y⟩
  | @gate _ f g hf hg =>
    obtain ⟨u,hsu,hh⟩ := hu f hf
    obtain ⟨v,hsv,hj⟩ := hu g hg
    obtain ⟨t₁,H,hH,he,hm⟩ := FreshNand.fixed k a b hab hr V hh hj
    obtain ⟨T,hT,hb,ht⟩ := gate k hs a b P hc hsu hsv t₁
    rw [one_mul,Nat.cast_one,one_mul]
    refine ⟨T,H,hT,hH,hb,he,?_⟩
    rintro _ rfl
    exact ⟨_,ht,hm⟩
  | parallel _ _ ih ij =>
    obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := ih hs hu
    obtain ⟨Y,J₁,hY,hj,hy,he,hz⟩ := ij (hs.trans hM) (keep k hM hF hu)
    rw [add_mul,Nat.cast_add,add_mul,← add_assoc]
    refine ⟨Y,J₁,hM.trans hY,hj.trans hF,hm.series hy,he.trans (add_le_add hf le_rfl),?_⟩
    rintro f (h|h)
    · exact keep k hY hj hx f h
    exact hz f h
  | series _ _ ih ij =>
    obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := ih hs hu
    obtain ⟨Y,J₁,hY,hj,hy,he,hz⟩ := ij (hs.trans hM) hx
    rw [add_mul,Nat.cast_add,add_mul,← add_assoc]
    exact ⟨Y,J₁,hM.trans hY,hj.trans hF,hm.series hy,he.trans (add_le_add hf le_rfl),hz⟩
  | budget _ hl ih =>
    obtain ⟨M,F,hM,hF,hm,hf,hx⟩ := ih hs hu
    exact ⟨M,F,hM,hF,hm.budget (Nat.mul_le_mul_right _ hl),
      hf.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl)
        (FreshNand.allowance_nonneg k a b hr V))),hx⟩

theorem transfer (hab : a ≠ b) (hr : 3 ≤ rounds k) (hc : Cost k V (P.eval k))
    {r : ℕ} (h : Builds U U' r) (hs : W ⊆ S) (hu : Holds k S G U) :
    ∃ (T : Pool) (H : Events), S ⊆ T ∧ H ⊆ G ∧
      Builds S T (12*r * (gateCost P).eval k) ∧
      loss k H ≤ loss k G + ((12*r:ℕ):ℝ)*allowance k a b V ∧ Holds k T H U' :=
  simulate k a b P hab hr hc (compile h) hs hu

end

end FormalProof4FHE.LWE.GSWOneCircular.NandWires

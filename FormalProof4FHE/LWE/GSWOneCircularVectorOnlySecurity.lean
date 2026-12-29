import FormalProof4FHE.LWE.GSWOneCircularVectorOnlyReduction

/-! # The alternating case and the remaining change of one matrix entry -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.VectorOnly
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open TFHE.NoiseBounds
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows encode)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open NativeTriangle (split_low split_large bits_fit scale_power)
open HelperEntropy (modulus_split)
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)

/-! ## A noisy vector comparison on an ordinary binary LWE input -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
section

variable (i : ℕ) {d : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus i)) d (Nat.choose d 2) → ProbComp Bool
local notation "Tri" => BatchTranscript (ZMod (modulus i)) d (Nat.choose d 2)
local notation "N" => Nat.choose d 2
local notation "w" => width i
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus i) d) (Nat.choose d 2)
local notation "Wire" => batch (modulus i) d (Nat.choose d 2) (width i)
local notation "All" => BatchTranscript (ZMod (modulus i)) d (count i)
local notation "base" => batch (modulus i) d (count i) (width i)
local notation "plain" s:arg => Tangent.Twin.fixed (narrow i) (count i) s
local notation "coins" => Fin (Nat.choose d 2) → Associated.Tape i
local notation "tape" => Associated.fill i (Nat.choose d 2)

def noisy (G : Mask) (F : Test) (Y : Tri) := F (Y.1 + rows G,Y.2)

def feed (h : N ≤ count i) (G : Mask) (F : Test) (Y : All) :=
  noisy i G F (firstCols h Y)

theorem uniform (h : N ≤ count i) (G : Mask) (F : Test) :
    score ($ᵗ All) (feed i h G F) = score ($ᵗ Tri) F := by
  simp only [score,feed,PartialSearch.event,SquaredBias.expectation_uniform_eq_sum_div,
    ← Fintype.expect_eq_sum_div_card]
  rw [AnchoredHint.prefix_average h (fun X ↦ Pr[= true | noisy i G F X].toReal)]
  refine Fintype.expect_equiv (Equiv.addRight ((rows G,0) : Tri)) _ _ fun X ↦ ?_
  obtain ⟨A,y⟩ := X
  simp [noisy,Prod.mk_add_mk]

theorem ordinary (h : N ≤ count i) (s : Bits d) (G : Mask) (F : Test) (a : ℕ)
    (o : Oriented.Plan d) :
    score (plain s) (feed i h G F) =
      𝔼 t : coins, 𝔼 A, Pr[= true | F (assemble a o s (tape t) G A false)].toReal := by
  unfold score feed
  rw [probOutput_congr rfl (prefix_law (narrow i) s h _),PartialSearch.event,
    AnchoredHint.fixed_mean,Finset.expect_comm]
  refine Finset.expect_congr rfl fun t _ ↦ ?_
  refine Fintype.expect_equiv rows.symm _ _ fun A ↦ ?_
  have hx : rows (rows.symm A + G) = A + rows G := by ext; rfl
  simp [noisy,AnchoredHint.fromCoins,assemble,increment,hx]

theorem compile (h : N ≤ count i) (G : Mask) (F : Test) {r : ℕ}
    (hf : Mixture Wire F r) :
    Mixture base (feed i h G F) ((d+1)*N*w*adder w + r) := by
  have hp : modulus i = 2^w := by unfold modulus; rfl
  have ht : BatchSize base w
      (fun X : All ↦ ((firstCols h X).1 + rows G,(firstCols h X).2)) (adder w) := by
    have hx := AnchoredHint.select (p := modulus i) (d := d) («w» := w) (Fin.castLE h)
    constructor
    · exact fun j c ↦ (plus hp (hx.mask j c) (constant (G c j))).budget (by omega)
    exact fun c ↦ (hx.body c).budget (Nat.zero_le _)
  exact NativeCoupled.compose _ (bundle ht) hf

end

end

/-! ## Absolute conditional gaps with arbitrary extra mask noise -/

section

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
section

variable (k : ℕ)
local notation "idx" => atRoot k
variable {d : ℕ}
local notation "Test" => BatchTranscript (ZMod (modulus (atRoot k))) d (Nat.choose d 2) → ProbComp Bool
local notation "Tri" => BatchTranscript (ZMod (modulus (atRoot k))) d (Nat.choose d 2)
local notation "N" => Nat.choose d 2
local notation "w" => width (atRoot k)
local notation "Mask" => Recycle.Table (Recycle.Vec (modulus (atRoot k)) d) (Nat.choose d 2)
local notation "Wire" => batch (modulus (atRoot k)) d (Nat.choose d 2) (width (atRoot k))
local notation "All" => BatchTranscript (ZMod (modulus (atRoot k))) d (count (atRoot k))
local notation "base" => batch (modulus (atRoot k)) d (count (atRoot k)) (width (atRoot k))
local notation "plain" s:arg => Tangent.Twin.fixed (narrow (atRoot k)) (count (atRoot k)) s
local notation "coins" => Fin (Nat.choose d 2) → Associated.Tape (atRoot k)
local notation "tape" => Associated.fill (atRoot k) (Nat.choose d 2)
local notation "shift" => width (atRoot k) - 2 * scale k
local notation "bill" P:arg => Polynomial.eval (atRoot k) (CoveredHint.budget (NativeTable.rescale P))
local notation "Ks" => Bits d

noncomputable def deviation (s : Ks) (G : Mask) (F : Test) :=
  |(𝔼 t : coins, 𝔼 A,
    Pr[= true | F (assemble shift (fun _ ↦ false) s (tape t) G A false)].toReal) -
    score ($ᵗ Tri) F|

theorem enough (hd : d ≤ dimension idx) : N ≤ count idx :=
  (Nat.choose_le_choose 2 (Nat.le_succ d)).trans
    ((Nat.le_add_right _ _).trans (AnchoredHint.room idx d hd))

theorem efficient (P : Polynomial ℕ) (hd : d ≤ dimension idx)
    (G : Mask) (F : Test) (hf : Mixture Wire F (P.eval k)) :
    Mixture base (feed idx (enough k hd) G F) (bill P) := by
  obtain ⟨I,hI,p,f,hp,ht,hf',he⟩ := compile idx (enough k hd) G F hf
  refine ⟨I,hI,p,f,hp,ht,fun x ↦ (hf' x).budget ?_,he⟩
  have hn := (Nat.choose_le_pow d 2).trans (Nat.pow_le_pow_left hd 2)
  simp only [CoveredHint.budget,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_pow,Polynomial.eval_ofNat,size_eq,adder,width,scale]
  exact Nat.add_le_add (by gcongr) (NativeTable.rescale_bound k P)

def Bound (n r j : ℕ) (ε : ℝ) :=
  ∀ (L : Type) [Fintype L], Fintype.card L ≤ j →
    ∀ (z : Bits n → L)
      (G : L → Recycle.Table (Recycle.Vec (modulus idx) n) (n.choose 2))
      (F : L → BatchTranscript (ZMod (modulus idx)) n (n.choose 2) → ProbComp Bool),
      (∀ l, Mixture (batch (modulus idx) n (n.choose 2) w) (F l) r) →
      (𝔼 s, deviation k s (G (z s)) (F (z s))) ≤ ε

theorem finite (P J : Polynomial ℕ) (hd : d ≤ dimension idx) {ε : ℝ}
    (h : ∀ (L : Type) [Fintype L], Fintype.card L ≤ (NativeTable.rescale J).eval idx →
      ∀ (z : Bits d → L) (F : L → All → ProbComp Bool),
        (∀ x, Mixture base (F x) (bill P)) →
        (𝔼 s, |score (plain s) (F (z s)) - score ($ᵗ All) (F (z s))|) ≤ ε) :
    Bound k d (P.eval k) (J.eval k) ε := by
  intro L hL hj z G F hf
  refine le_trans (le_of_eq (Finset.expect_congr rfl ?_))
    (h L (hj.trans (NativeTable.rescale_bound k J)) z
      (fun l ↦ feed idx (enough k hd) (G l) (F l))
      (fun l ↦ efficient k P hd _ _ (hf l)))
  intro s _
  rw [uniform,ordinary _ _ _ _ _ shift (fun _ ↦ false)]
  rfl

end

end

/-! ## The game with independent narrow errors and no ordinary side input -/

section

variable (m : DimFamily)
local notation "len" i:arg => DimFamily.len m i
local notation "plan" i:arg => Oriented.Plan (m.len i)
local notation "ks" i:arg => Bits (m.len i)
local notation "body" i:arg => TableSeed.Errors m i
local notation "mask" i:arg => TableSeed.Masks m i
local notation "test" i:arg => NativeTriangle.Table m i → ProbComp Bool
local notation "wire" i:arg => NativeTriangle.signals m i
local notation "fair" i:arg F:arg => score ($ᵗ (NativeTriangle.Table m i)) F
local notation "readout" i:arg D:arg => BareTriangle.observer m i D

local notation "idx" i:arg => atRoot i
local notation "N" i:arg => Nat.choose (m.len i) 2
local notation "scalar" i:arg => Fin (Nat.choose (m.len i) 2) → Associated.Tape (atRoot i)
local notation "each" i:arg => Fin (Nat.choose (m.len i) 2) → Fin (m.len i) → Associated.Tape (atRoot i)

abbrev Draws (i : ℕ) := (ks i) × ((each i) × (scalar i))

def direction (i : ℕ) (_ : Draws m i) : plan i := fun _ ↦ false

def chosen (i : ℕ) (z : Draws m i) : ks i := z.1

def firstError (i : ℕ) (z : Draws m i) : body i :=
  Associated.fill (idx i) (N i) z.2.2

def lowerErrors (i : ℕ) (z : Draws m i) : mask i :=
  fun c ↦ Associated.fill (idx i) (len i) (z.2.1 c)

theorem allowed : SizeBound m (firstError m) (lowerErrors m) ((Polynomial.X+1)^4) := by
  filter_upwards [smaller] with i hi
  intro z
  have h : narrowPrecision (atRoot i) ≤ ((Polynomial.X+1)^4 : Polynomial ℕ).eval i := by
    simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one]
    exact Nat.pow_le_pow_left (Nat.succ_le_succ hi) _
  exact ⟨fun _ ↦ (Associated.bounded _ _).trans h,fun _ _ ↦ (Associated.bounded _ _).trans h⟩

noncomputable def biasAt (i : ℕ) (tag : Bool) (F : test i) :=
  gap m (direction m) (chosen m) (firstError m) (lowerErrors m) i tag F

theorem tagged (hl : Hard dimension) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (biasAt m i true (readout i (D i)))) :=
  circular_iff m _ _ _ _ hl (allowed m)

theorem tagged_suffices (hl : Hard dimension)
    (hs : ∀ (P : Polynomial ℕ) (F : ∀ i, test i),
      (∀ᶠ i in atTop, Mixture (wire i) (F i) (P.eval i)) →
      negligible (fun i ↦ ENNReal.ofReal (biasAt m i true (F i)))) :
    Circular :=
  sufficient m _ _ _ _ hl (allowed m) hs

theorem apply_bound (i : ℕ) (F : test i) (r : ℕ) {ε : ℝ}
    (h : Bound i (len i) r 1 ε) (hf : Mixture (wire i) F r) :
    biasAt m i false F ≤ ε := by
  unfold biasAt gap
  rw [NativePad.avg_prod]
  simp_rw [NativePad.avg_prod]
  rw [Finset.expect_comm]
  rw [← Finset.expect_const (ι := each i) Finset.univ_nonempty (fair i F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun g _ ↦ ?_)
  rw [← Finset.expect_const (ι := ks i) Finset.univ_nonempty (fair i F),
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [mean_eq]
  exact h Unit (by simp) (fun _ ↦ ())
    (fun _ c ↦ Associated.fill (idx i) (len i) (g c)) (fun _ ↦ F) (fun _ ↦ hf)

end

/-! ## The unmodified alternating matrices give security for every polynomial test -/

section

variable (u : AnchoredHint.Range)

def useRange : DimFamily where
  len i := min (dimension i) (u.dim (atRoot i))
  upper _ := Nat.min_le_left _ _
  lower i hi := le_min (Nat.min_le_left _ _) (AnchoredHint.lower u i hi)

theorem size_eq_inner (i : ℕ) (hi : atRoot i ≤ i) :
    (useRange u).len i = u.dim (atRoot i) := by
  refine min_eq_right ((u.upper _).trans ?_)
  rw [dim_formula,dim_formula]
  gcongr

theorem estimate (hl : Hard u.dim) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, Bound i ((useRange u).len i) (P.eval i) (J.eval i) (ε i) := by
  obtain ⟨ε,he,h⟩ := NativeBlock.short_secure u.dim hl
    (CoveredHint.budget (NativeTable.rescale P)) (NativeTable.rescale J)
  refine ⟨fun i ↦ ε (atRoot i),index_negligible he,?_⟩
  filter_upwards [smaller] with i hi
  rw [size_eq_inner u i hi]
  exact finite i P J (u.upper _) (h _)

local notation "trials" i:arg => NativeTriangle.Table (useRange u) i → ProbComp Bool
local notation "signs" i:arg => NativeTriangle.signals (useRange u) i
local notation "full" i:arg D:arg => BareTriangle.observer (useRange u) i D

theorem untagged (hl : Hard u.dim) (P : Polynomial ℕ) (F : ∀ i, trials i)
    (hf : ∀ᶠ i in atTop, Mixture (signs i) (F i) (P.eval i)) :
    negligible (fun i ↦ ENNReal.ofReal (biasAt (useRange u) i false (F i))) := by
  obtain ⟨ε,he,h⟩ := estimate u hl P 1
  refine negligible_of_eventuallyLE ?_ he
  filter_upwards [h,hf] with i hi hv
  rw [Polynomial.eval_one] at hi
  exact ENNReal.ofReal_le_ofReal (apply_bound _ _ _ _ hi hv)

theorem same_size (hl : Hard u.dim) :
    Circular ↔ ∀ (P : Polynomial ℕ) (D : ∀ i, ViewObserver i), Small D P →
      negligible (fun i ↦ ENNReal.ofReal (biasAt (useRange u) i true (full i (D i)))) :=
  tagged (useRange u)
    (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension u.upper hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.VectorOnly

import FormalProof4FHE.LWE.GSWOneCircularVectorOnlySecurity

/-! # Affine descriptions of hidden matrix responses on a set of free bits -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.PhaseForm
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open Extrapolate (score)
open Mini.Remix (atRoot smaller)
open NativeTriangle (DimFamily)
open Recycle (rows)
open PrecisionGates (twoWidths)
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Bridge (prefix_law firstCols)
open AnchoredHint (attachOne raw headRow)
open CoveredHint (Few)
open NativeBlock (Apart Consistent)
open Mini.Remix (index_negligible)

open Tangent.Clique.Direct.Flip.Original (size size_eq)

/-! ## Only the dot product of a displacement affects the vector law -/

section

variable {p d : ℕ} [NeZero p]
local notation "Mask" => Recycle.Table (Recycle.Vec p d) (Nat.choose d 2)
local notation "Arow" => Matrix (Fin d) (Fin (Nat.choose d 2)) (ZMod p)
local notation "Body" => Fin (Nat.choose d 2) → ZMod p
local notation "Tri" => BatchTranscript (ZMod p) d (Nat.choose d 2)
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "vec" => Fin (d.choose 2) → Fin (d+1) → ZMod p
local notation "Box" => Fin (d.choose 2) → Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)

def head (Z : vec) : Body := fun c ↦ Z c 0
def tail (Z : vec) : Mask := fun c i ↦ Z c i.succ
def phase (s : Bits d) (Z : vec) : Body := fun c ↦ (key s) ⬝ᵥ (Z c)
def translate (Z : vec) (X : Tri) : Tri := (X.1 + rows (tail Z),X.2 - head Z)
def draw (s : Bits d) (Z : vec) (f : Body) (G : Mask) (T : Box) :=
  VectorOnly.read f G (raw s T - Z)

omit [NeZero p] in
theorem split (s : Bits d) (Z : vec) :
    phase s Z = head Z + (bits s) ᵥ* rows (tail Z) := by
  funext c
  simp only [phase,dotProduct,Fin.sum_univ_succ,AnchoredHint.head,one_mul,AnchoredHint.tail]
  rfl

omit [NeZero p] in
theorem read (s : Bits d) (Z : vec) (f : Body) (G : Mask) (A : Arow) :
    VectorOnly.read f G (headRow ((bits s) ᵥ* A) (-A) - Z) =
      translate Z (A + rows G,(bits s) ᵥ* A + f) := by
  refine Prod.ext ?_ ?_
  · ext i c
    change -(headRow ((bits s) ᵥ* A) (-A) c i.succ - Z c i.succ) + G c i =
      A i c + G c i + Z c i.succ
    simp only [headRow,Fin.cons_succ,show (-A) i c = -A i c by rfl]
    abel
  funext c
  simp only [VectorOnly.read,translate,Pi.sub_apply,Pi.add_apply,headRow,Fin.cons_zero,head]
  abel

theorem law (s : Bits d) (Z : vec) (f : Body) (G : Mask) (F : Tri → ℝ) :
    (𝔼 T, F (draw s Z f G T)) =
      𝔼 A : Arow, F (translate Z (A + rows G,(bits s) ᵥ* A + f)) := by
  unfold draw
  rw [AnchoredHint.average s (fun Y ↦ F (VectorOnly.read f G (Y - Z)))]
  exact Finset.expect_congr rfl fun A _ ↦ congrArg F (read _ _ _ _ _)

theorem same (s : Bits d) (Z W : vec) (h : phase s Z = phase s W)
    (f : Body) (G : Mask) (F : Tri → ℝ) :
    (𝔼 T, F (draw s Z f G T)) = 𝔼 T, F (draw s W f G T) := by
  rw [law,law]
  refine Fintype.expect_equiv (Equiv.addRight (rows (tail Z) - rows (tail W))) _ _
    fun A ↦ congrArg F (Prod.ext ?_ ?_)
  · simp only [translate,Equiv.coe_addRight]
    abel
  rw [split,split] at h
  simp only [translate,Equiv.coe_addRight,vecMul_add,vecMul_sub]
  rw [show (bits s) ᵥ* rows (tail Z) = head W + (bits s) ᵥ* rows (tail W) - head Z
    from eq_sub_of_add_eq' h]
  abel

end

/-! ## Removing all alternating entries in the hidden part -/

section

variable {p d : ℕ} [NeZero p]
local notation "P" => ZMod p
local notation "Square" => Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "Pos" => Fin (d+1)
local notation "Word" => Fin (d+1) → ZMod p
local notation "Cells" => Finset (Fin d)
open CoveredHint (inside exterior)

def Cancels (U : Cells) (K : Square) :=
  ∀ i j, inside U i = true → inside U j = true → i ≠ j → K i j + K j i = 0

def upper (U : Cells) (K : Square) : Square :=
  Matrix.of fun i j ↦ if inside U i ∧ inside U j ∧ i < j then K i j else 0

def reduced (U : Cells) (K : Square) :=
  K - (upper U K - (upper U K)ᵀ)

omit [NeZero p] in
theorem vanish {U : Cells} {K : Square} (hk : Cancels U K)
    (i j : Pos) (hi : inside U i = true) (hj : inside U j = true) (hne : i ≠ j) :
    reduced U K i j = 0 := by
  have he := hk _ _ hi hj hne
  rcases lt_or_gt_of_ne hne with h|h
  · simp [reduced,upper,hi,hj,h,h.not_gt]
  · simp [reduced,upper,Function.swap,hi,hj,h,h.not_gt,he]

omit [NeZero p] in
theorem unchanged (U : Cells) (K : Square) (y : Word) :
    y ⬝ᵥ (reduced U K *ᵥ y) = y ⬝ᵥ (K *ᵥ y) := by
  rw [reduced,sub_mulVec,dotProduct_sub,AlternatingHint.alternating,sub_zero]

def atRow (i : Pos) (a : P) : Word := fun j ↦ if j = i then a else 0

omit [NeZero p] in
theorem lookup (i : Pos) (a : P) (y : Word) : y ⬝ᵥ atRow i a = y i * a := by
  simp [dotProduct,atRow,mul_ite]

/-- Replace a product by one exterior factor times the remaining bit.
For a diagonal term one copy of the bit suffices. -/
def pair (U : Cells) (s : Bits d) (i j : Pos) : Word :=
  if i = j then atRow i 1
  else if inside U i then
    if inside U j then 0 else atRow i ((key s) j)
  else atRow j ((key s) i)

omit [NeZero p] in
theorem fixed {U : Cells} {s t : Bits d} (ha : Apart U s t) (i j : Pos) :
    pair (p := p) U t i j = pair U s i j := by
  unfold pair
  split
  · rfl
  cases hi : inside U i with
  | false =>
    have h := exterior ha _ hi
    simp [binaryEmbed,h]
  | true =>
    cases hj : inside U j with
    | true => rfl
    | false =>
      have h := exterior ha _ hj
      simp [binaryEmbed,h]

omit [NeZero p] in
theorem read_pair {U : Cells} {K : Square} (hk : Cancels U K)
    (s : Bits d) (i j : Pos) :
    reduced U K i j * ((key s) ⬝ᵥ pair U s i j) =
      (key s) i * (reduced U K i j * (key s) j) := by
  by_cases h : i = j
  · subst j
    simp only [pair,ite_true,lookup,mul_one]
    cases hi : attachOne s i <;> simp [binaryEmbed,hi]
  cases hi : inside U i <;> cases hj : inside U j
  · simp [pair,h,hi,lookup]; ring
  · simp [pair,h,hi,lookup]; ring
  · simp [pair,h,hi,hj,lookup]; ring
  · simp [vanish hk _ _ hi hj h]

end

/-! ## An affine representation on each exterior class -/

section

variable {p d : ℕ} [NeZero p]
local notation "vec" => Fin (d.choose 2) → Fin (d+1) → ZMod p
local notation "Box" => Fin (d.choose 2) → Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "Square" => Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "Word" => Fin (d+1) → ZMod p
local notation "Cells" => Finset (Fin d)
open CoveredHint (inside exterior)

def column (U : Cells) (s : Bits d) (K : Square) : Word :=
  ∑ i, ∑ j, (reduced U K i j) • pair U s i j

omit [NeZero p] in
theorem contact {U : Cells} {K : Square} (hk : Cancels U K) (s : Bits d) :
    (key s) ⬝ᵥ column U s K = (key s) ⬝ᵥ (K *ᵥ (key s)) := by
  rw [← unchanged U]
  simp only [column,dotProduct_sum,dotProduct_smul,smul_eq_mul,read_pair hk]
  simp only [dotProduct,mulVec,Finset.mul_sum]

omit [NeZero p] in
theorem column_fixed {U : Cells} {s t : Bits d} (ha : Apart U s t) (K : Square) :
    column U t K = column U s K := by
  simp_rw [column,fixed ha]

def form (s : Bits d) (K : Box) : vec := fun c ↦ K c *ᵥ (key s)

def model (U : Cells) (s : Bits d) (K : Box) : vec := fun c ↦ column U s (K c)

omit [NeZero p] in
theorem represents {U : Cells} {K : Box} (hk : ∀ c, Cancels U (K c)) (s : Bits d) :
    phase s (form s K) = phase s (model U s K) := by
  funext c
  exact (contact (hk c) s).symm

omit [NeZero p] in
theorem few (U : Bits d → Cells) (hu : Consistent U) (K : Bits d → Box)
    {Y : Type} (F : Bits d → Y) {j : ℕ}
    (hj : Few U (fun s ↦ (K s,F s)) j) :
    Few U (fun s ↦ (model (U s) s (K s),F s)) j := by
  let describe := fun s (A : Box) ↦ model (U s) s A
  have hc (s t) (ha : Apart (U s) s t) : describe t = describe s := by
    funext A c
    change column (U t) t (A c) = column (U s) s (A c)
    rw [hu _ _ ha,column_fixed ha]
  exact CoveredHint.compose U (CoveredHint.together U hj hc)
    (fun t ↦ (t.1 t.2.1,t.2.2))

end

/-! ## A necessary and sufficient identity for affine restriction to a cell -/

section

variable {p d : ℕ} [NeZero p]
local notation "I" => Fin d
local notation "bits" s:arg => binaryEmbed (R := ZMod p) s
local notation "Square" => Matrix (Fin (d+1)) (Fin (d+1)) (ZMod p)
local notation "key" s:arg => binaryEmbed (R := ZMod p) (attachOne s)
local notation "Pos" => Fin (d+1)
local notation "Word" => Fin (d+1) → ZMod p
local notation "Cells" => Finset (Fin d)
open CoveredHint (inside exterior)

/-- Equality with a single affine form on the free bits of the cell. -/
def LinearOn (U : Cells) (s : Bits d) (K : Square) :=
  ∃ v : Word, ∀ t, Apart U s t → (key t) ⬝ᵥ (K *ᵥ (key t)) = (key t) ⬝ᵥ v

omit [NeZero p] in
theorem cross (K : Square) (i j : Pos) :
    Pi.single i 1 ⬝ᵥ (K *ᵥ Pi.single j 1) = K i j := by
  rw [single_dotProduct,one_mul]
  change K i ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single,mul_one]

omit [NeZero p] in
theorem mixed (K : Square) (u v : Word) (i j : Pos)
    (h : ∀ z ∈ ({u,u+Pi.single i 1,u+Pi.single j 1,
      u+Pi.single i 1+Pi.single j 1} : Finset Word), z ⬝ᵥ (K *ᵥ z) = z ⬝ᵥ v) :
    K i j + K j i = 0 := by
  let f := fun z : Word ↦ z ⬝ᵥ (K *ᵥ z)
  have hf : f (u+Pi.single i 1+Pi.single j 1) - f (u+Pi.single i 1) -
      (f (u+Pi.single j 1) - f u) = 0 := by
    unfold f
    rw [h _ (by simp),h _ (by simp),h _ (by simp),h _ (by simp)]
    simp only [add_dotProduct]
    abel
  refine Eq.trans ?_ hf
  simp only [f,mulVec_add,add_dotProduct,dotProduct_add,cross]
  abel

omit [NeZero p] in
theorem set_one (s : Bits d) (i : I) (hi : s i = false) :
    (key (Function.update s i true)) = (key s) + Pi.single i.succ 1 := by
  funext j
  cases j using Fin.cases with
  | zero => simp [AnchoredHint.head,(Fin.succ_ne_zero i).symm]
  | succ j =>
    by_cases hj : j = i <;> simp [attachOne,binaryEmbed,
      hj,hi]

omit [NeZero p] in
theorem necessary (U : Cells) (s : Bits d) (K : Square) (h : LinearOn U s K) :
    Cancels U K := by
  obtain ⟨v,h⟩ := h
  intro i j hi hj hne
  cases i using Fin.cases with
  | zero => simp [CoveredHint.inside] at hi
  | succ i =>
    cases j using Fin.cases with
    | zero => simp [CoveredHint.inside] at hj
    | succ j =>
      simp [CoveredHint.inside] at hi hj
      have hij : j ≠ i := fun he ↦ hne (congrArg Fin.succ he.symm)
      let a : Bits d := fun z ↦ if z ∈ U then false else s z
      have ia : a i = false := by simp [a,hi]
      have ja : a j = false := by simp [a,hj]
      have jb : Function.update a i true j = false := by simp [hij,ja]
      have ha : Apart U s a := fun z hz ↦ by simp [a,hz]
      have put {b} (hb : Apart U s b) (l : I) (hl : l ∈ U) :
          Apart U s (Function.update b l true) := by
        intro z hz
        have hzl : z ≠ l := fun eq ↦ hz (eq.symm ▸ hl)
        simpa [Function.update_apply,hzl] using hb z hz
      refine mixed K (key a) v i.succ j.succ ?_
      intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact h _ ha
      · rw [← set_one a i ia]
        exact h _ (put ha i hi)
      · rw [← set_one a j ja]
        exact h _ (put ha j hj)
      · rw [← set_one a i ia,← set_one _ j jb]
        exact h _ (put (put ha i hi) j hj)

omit [NeZero p] in
theorem iff_cancels (U : Cells) (s : Bits d) (K : Square) :
    LinearOn U s K ↔ Cancels U K := by
  refine ⟨necessary U s K,fun hk ↦ ⟨column U s K,fun t ha ↦ ?_⟩⟩
  rw [← column_fixed ha,contact hk]

end

end FormalProof4FHE.LWE.GSWOneCircular.PhaseForm

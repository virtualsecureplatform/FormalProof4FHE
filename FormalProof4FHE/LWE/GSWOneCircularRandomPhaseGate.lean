import FormalProof4FHE.LWE.GSWOneCircularRoundSecurityFamily

/-! # One high-bit operation on a uniform row suffices for NAND -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.RandomPhase
open OracleComp Matrix Finset
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters BoundedMoment TFHE.NoiseBounds
open StoredParity.Circuit.Correction.Worst.Padding
open RefreshStep (Near value liftBit)
open DigitRound (encrypt)
open FreshNand (nand)

/-! ## Changing two input columns into one test of a phase digit -/

section
variable {q d n : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "MatrixQ" => Matrix (Fin d) (Fin n) (ZMod q)
local notation "Ys" => Fin n → ZMod q
local notation "Tr" => BatchTranscript (ZMod q) d n
local notation "Keys" => Bits d
local notation "Mag" => LatticeCrypto.centeredRepr
local notation "Pair" => Bool × Bool
local notation "Z" => Fin n

inductive Part where
  | left | right | both

def select (c : Part) (x y : R) : R :=
  match c with
  | .left => x
  | .right => y
  | .both => x+y

def digit (c : Part) (z : Pair) : Bool :=
  match c with
  | .left => z.1
  | .right => z.2
  | .both => z.1 ^^ z.2

def mark (q : ℕ) (a b : Z) (z : Pair) (i : Z) : ZMod q :=
  if i = a then liftBit q z.1 else if i = b then liftBit q z.2 else 0

def change (a b : Z) (c : Part) (A : MatrixQ) : MatrixQ :=
  Matrix.of fun i j ↦ if j = a then select c (A i a) (A i b)
    else if j = b then (match c with | .right => A i a | _ => A i b) else A i j

def undo (a b : Z) (c : Part) (A : MatrixQ) : MatrixQ :=
  Matrix.of fun i j ↦ if j = a then (match c with
    | .left => A i a | .right => A i b | .both => A i a - A i b)
    else if j = b then (match c with | .right => A i a | _ => A i b) else A i j

def transform (a b : Z) (hab : a ≠ b) (c : Part) : MatrixQ ≃ MatrixQ where
  toFun := change a b c
  invFun := undo a b c
  left_inv A := by
    ext i j
    by_cases ha : j = a <;> by_cases hb : j = b <;> cases c <;>
      simp_all [change,undo,select,Ne.symm hab]
  right_inv A := by
    ext i j
    by_cases ha : j = a <;> by_cases hb : j = b <;> cases c <;>
      simp_all [change,undo,select,Ne.symm hab]

omit [NeZero q] in
theorem linear (a b : Z) (c : Part) (A : MatrixQ) (s : Keys) :
    (binaryEmbed s ᵥ* change a b c A) a =
      select c ((binaryEmbed s ᵥ* A) a) ((binaryEmbed s ᵥ* A) b) := by
  cases c <;> simp [change,select,vecMul,dotProduct,mul_add,Finset.sum_add_distrib]

def masked (b : Z) (A : MatrixQ) : MatrixQ :=
  Matrix.of fun i j ↦ if j = b then 0 else A i j

def hidden (a b : Z) (s : Keys) (f : Ys) (A : MatrixQ) (y : R) : Tr :=
  (masked b A,fun j ↦ if j = a then y else if j = b then 0 else (binaryEmbed s ᵥ* A) j + f j)

def input (a b : Z) (c : Part) (r : R) (X : Tr) : Tr :=
  (masked b (change a b c X.1),fun j ↦ if j = a then select c (X.2 a) (X.2 b) + r
    else if j = b then 0 else X.2 j)

omit [NeZero q] in
theorem twice (he : q = 2*(q/2)) : (↑(q/2:ℕ):R) + ↑(q/2:ℕ) = 0 := by
  rw [← Nat.cast_add,← two_mul]
  exact (congrArg (fun z : ℕ ↦ (z:R)) he.symm).trans (ZMod.natCast_self _)

omit [NeZero q] in
theorem select_bit (he : q = 2*(q/2)) (c : Part) (z : Pair) :
    select c (liftBit q z.1) (liftBit q z.2) = liftBit q (digit c z) := by
  rcases z with ⟨_|_,_|_⟩ <;> cases c <;> simp [select,liftBit,digit,twice he]

omit [NeZero q] in
theorem joined (a b : Z) (hab : a ≠ b) (he : q = 2*(q/2))
    (c : Part) (r : R) (s : Keys) (f : Ys) (A : MatrixQ) (z : Pair) :
    input a b c r (encrypt s (mark q a b z + f) A) =
      hidden a b s f (change a b c A)
        ((binaryEmbed s ᵥ* change a b c A) a +
          (liftBit q (digit c z) + select c (f a) (f b)) + r) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases ha : j = a
  · subst j
    simp only [input,encrypt,hidden,Pi.add_apply,mark,↓reduceIte,ite_eq_right hab.symm,linear,
      ← select_bit he]
    cases c <;> simp only [select]
    abel
  by_cases hb : j = b
  · simp [input,hidden,hb,hab.symm]
  simp [input,encrypt,hidden,ha,hb,mark,vecMul,dotProduct,change]

omit [NeZero q] in
theorem read (a b : Z) (hab : a ≠ b) (s : Keys) (f : Ys) (A : MatrixQ) (y : R) :
    (hidden a b s f A y).2 a -
      (binaryEmbed s ᵥ* (hidden a b s f A y).1) a = y - (binaryEmbed s ᵥ* A) a := by
  simp [hidden,masked,hab,vecMul,dotProduct]

theorem short (c : Part) (x y : R) (e : ℕ)
    (hx : (Mag x).natAbs ≤ e) (hy : (Mag y).natAbs ≤ e) :
    (Mag (select c x y)).natAbs ≤ 2*e := by
  cases c with
  | left => exact hx.trans (by omega)
  | right => exact hy.trans (by omega)
  | both => exact (centeredRepr_add_natAbs_le x y).trans (by omega)

end

/-! ## A public interval shift puts the chosen bit in the high digit -/

section
variable {q d n : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "Row" => (Fin d → ZMod q) × ZMod q
local notation "MatrixQ" => Matrix (Fin d) (Fin n) (ZMod q)
local notation "Ys" => Fin n → ZMod q
local notation "Tr" => BatchTranscript (ZMod q) d n
local notation "Keys" => Bits d
local notation "Map" => BatchTranscript (ZMod q) d n → (Fin d → ZMod q) × ZMod q
local notation "Mag" => LatticeCrypto.centeredRepr
local notation "Pair" => Bool × Bool
local notation "Z" => Fin n

variable {h : ℕ}
local notation "Coin" => Fin h

def offset (q : ℕ) (i : Coin) : ZMod q := ↑(h+i.val)

def top (x : R) := decide (q/2 ≤ x.val)

def quarter (q : ℕ) (x : Bool) : ZMod q := if x then (↑(q/4:ℕ)) else 0

omit [NeZero q] in
theorem decoded (hq : q = 8*h) (z : Bool) (f : R) (hf : (Mag f).natAbs ≤ h)
    (i : Coin) : top (liftBit q z + f + offset q i) = z := by
  let x := if z then q/2 else 0
  let a := (x:ℤ) + Mag f + (h+i.val:ℕ)
  have h₀ : (x:R) = liftBit q z := by cases z <;> simp [x,liftBit]
  have he : (a:R) = liftBit q z + f + offset q i := by
    simp only [a,offset,Int.cast_add,Int.cast_natCast,← LatticeCrypto.centeredRepr_intCast,h₀]
  have hv : 0 ≤ a ∧ a < q := by unfold a x; split <;> omega
  have ha : (a.toNat:R) = (a:R) := by rw [← Int.cast_natCast,Int.toNat_of_nonneg hv.1]
  rw [top,← he,← ha,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega)]
  cases z <;> simp only [a,x,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,decide_eq_false_iff_not]
    <;> omega

omit [NeZero q] in
theorem injective (hq : q = 8*h) (x : R) : Function.Injective
    (fun i : Coin ↦ x + offset q i) := by
  intro i j he
  have hh := congrArg ZMod.val (add_left_cancel he : offset q i = offset q j)
  rw [offset,offset,ZMod.val_natCast,ZMod.val_natCast,
    Nat.mod_eq_of_lt (by omega : h+i.val < q),Nat.mod_eq_of_lt (by omega : h+j.val < q)] at hh
  exact Fin.ext (by omega)

def target (a : Z) (s : Keys) (X : Tr) :=
  top (X.2 a - (binaryEmbed s ᵥ* X.1) a)

theorem correct (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (c : Part)
    (i : Coin) (s : Keys) (f : Ys) (hf : ∀ j, (Mag (f j)).natAbs ≤ h/2)
    (A : MatrixQ) (z : Pair) :
    target a s (input a b c (offset q i) (encrypt s (mark q a b z + f) A)) = digit c z := by
  rw [joined a b hab (by omega),target,read _ _ hab,add_assoc,add_sub_cancel_left]
  exact decoded hq _ _ ((short c _ _ _ (hf a) (hf b)).trans (by omega)) _

theorem density (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (c : Part)
    (s : Keys) (f : Ys) (z : Pair) (F : Tr → ℝ) (hF : ∀ X, 0 ≤ F X) :
    (𝔼 A : MatrixQ, 𝔼 i : Coin, F (input a b c (offset q i)
      (encrypt s (mark q a b z + f) A))) ≤
      8 * 𝔼 A : MatrixQ, 𝔼 y, F (hidden a b s f A y) := by
  let _ : NeZero h := ⟨by
    have := NeZero.pos q
    omega⟩
  rw [← Fintype.expect_equiv (transform a b hab c)
    (fun A ↦ 𝔼 y, F (hidden a b s f (change a b c A) y))
    (fun A ↦ 𝔼 y, F (hidden a b s f A y)) (fun _ ↦ rfl),mul_expect]
  refine expect_le_expect fun A _ ↦ ?_
  let x := (binaryEmbed s ᵥ* change a b c A) a +
    (liftBit q (digit c z) + select c (f a) (f b))
  have ht := BitContraction.compare (m := 8)
    (show Fintype.card R ≤ 8*Fintype.card (Coin) by rw [ZMod.card,Fintype.card_fin,hq])
    (fun i ↦ x + offset q i) (injective hq x)
    (fun y ↦ F (hidden a b s f (change a b c A) y)) (fun _ ↦ hF _)
  simp only [joined a b hab (by omega : q = 2*(q/2))]
  simpa only [Nat.cast_ofNat] using! ht

def merge (x y z : Row) : Row :=
  (0,liftBit q true) - x - y + z

omit [NeZero q] in
theorem truth (hq : q = 8*h) (z : Pair) :
    liftBit q true - quarter q z.1 - quarter q z.2 + quarter q (z.1 ^^ z.2) =
      liftBit q (nand z) := by
  have hh : (↑(q/2:ℕ):R) = ↑(q/4:ℕ) + (↑(q/4:ℕ):R) := by
    rw [← Nat.cast_add,show q/4 + q/4 = q/2 by omega]
  rcases z with ⟨_|_,_|_⟩ <;> simp [nand,liftBit,quarter,hh]

theorem accurate (hq : q = 8*h) (s : Keys) (z : Pair) (e : ℕ) (x y t : Row)
    (hx : Near s x (quarter q z.1) e) (hy : Near s y (quarter q z.2) e)
    (ht : Near s t (quarter q (z.1 ^^ z.2)) e) :
    Near s (merge x y t) (liftBit q (nand z)) (3*e) := by
  have he : value s (merge x y t) - liftBit q (nand z) =
      (value s t - quarter q (z.1 ^^ z.2)) - (value s x - quarter q z.1) -
        (value s y - quarter q z.2) := by
    rw [← truth hq z]
    simp only [value,merge,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,dotProduct_add,
      dotProduct_sub,dotProduct_zero]
    abel
  rw [Near,he]
  exact (centeredRepr_sub_natAbs_le _ _).trans ((Nat.add_le_add
    ((centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add ht hx)) hy).trans (by omega))

def run (a b : Z) (r : R) (V : Map) (X : Tr) : Row :=
  merge (V (input a b .left r X)) (V (input a b .right r X)) (V (input a b .both r X))

end

/-! ## Bounding all three dependent calls by one uniform-row test -/

section
variable {q d n : ℕ} [NeZero q]
local notation "R" => ZMod q
local notation "MatrixQ" => Matrix (Fin d) (Fin n) (ZMod q)
local notation "Ys" => Fin n → ZMod q
local notation "Tr" => BatchTranscript (ZMod q) d n
local notation "Keys" => Bits d
local notation "Map" => BatchTranscript (ZMod q) d n → (Fin d → ZMod q) × ZMod q
local notation "Mag" => LatticeCrypto.centeredRepr
local notation "Pair" => Bool × Bool
local notation "Z" => Fin n

variable {h : ℕ}
local notation "Coin" => Fin h

noncomputable def loss (a : Z) (e : ℕ) (V : Map) (s : Keys) (X : Tr) : ℝ :=
  if Near s (V X) (quarter q (target a s X)) e then 0 else 1

noncomputable def gateLoss (e : ℕ) (V : Map) (s : Keys) (z : Pair) (X : Tr) : ℝ :=
  if Near s (V X) (liftBit q (nand z)) e then 0 else 1

noncomputable def localRisk (a b : Z) (e : ℕ) (V : Map) (s : Keys) (f : Ys) :=
  𝔼 A, 𝔼 y, loss a e V s (hidden a b s f A y)

omit [NeZero q] in
theorem nonneg (a : Z) (e : ℕ) (V : Map) (s : Keys) (X : Tr) :
    0 ≤ loss a e V s X := by
  unfold loss
  split <;> norm_num

theorem probability (A B C D : Prop) (h : A → B → C → D) :
    (if D then (0:ℝ) else 1) ≤ (if A then 0 else 1) + (if B then 0 else 1) +
      (if C then 0 else 1) := by
  by_cases ha : A <;> by_cases hb : B <;> by_cases hc : C <;> by_cases hd : D <;>
    norm_num [ha,hb,hc,hd]
  exact hd (h ha hb hc)

theorem point (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (e : ℕ)
    (V : Map) (s : Keys) (f : Ys) (hf : ∀ j, (Mag (f j)).natAbs ≤ h/2)
    (z : Pair) (A : MatrixQ) (i : Coin) :
    let X := encrypt s (mark q a b z + f) A
    let r := offset q i
    gateLoss (3*e) (run a b r V) s z X ≤ loss a e V s (input a b .left r X) +
      loss a e V s (input a b .right r X) + loss a e V s (input a b .both r X) := by
  intro X r
  have ht (c : Part) : target a s (input a b c r X) = digit c z :=
    correct hq a b hab c i s f hf A z
  simp only [gateLoss,loss,ht,digit,run]
  exact probability _ _ _ _ (accurate hq s z e _ _ _)

theorem fixed (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (e : ℕ)
    (V : Map) (s : Keys) (f : Ys) (hf : ∀ j, (Mag (f j)).natAbs ≤ h/2) (z : Pair) :
    (𝔼 A : MatrixQ, 𝔼 i : Coin, gateLoss (3*e) (run a b (offset q i) V) s z
      (encrypt s (mark q a b z + f) A)) ≤ 24*localRisk a b e V s f := by
  refine (expect_le_expect fun A _ ↦ expect_le_expect fun i _ ↦
    point hq a b hab e V s f hf z A i).trans ?_
  simp only [Finset.expect_add_distrib]
  have hd := fun c ↦ density hq a b hab c s f z _ (nonneg a e V s)
  unfold localRisk
  linarith only [hd .left,hd .right,hd .both]

noncomputable def risk (a b : Z) (e : ℕ) (V : Map) (μ : ProbComp (Fin n → R)) :=
  𝔼 s, expectation μ (localRisk a b e V s)

noncomputable def failure (a b : Z) (e : ℕ) (V : Map) (μ : ProbComp (Fin n → R)) :=
  𝔼 s, 𝔼 z : Pair,
    expectation (RoundLaw.ordinary s (mark q a b z) μ) (gateLoss e V s z)

theorem average (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (e : ℕ)
    (V : Map) (μ : ProbComp (Fin n → R))
    (hf : ∀ f ∈ support μ, ∀ j, (Mag (f j)).natAbs ≤ h/2)
    (s : Keys) (z : Pair) :
    (𝔼 i : Coin, expectation (RoundLaw.ordinary s (mark q a b z) μ)
      (gateLoss (3*e) (run a b (offset q i) V) s z)) ≤
      24 * expectation μ (localRisk a b e V s) := by
  have hh : 0 < h := by have hq' := NeZero.pos q; omega
  let _ : NeZero h := ⟨hh.ne'⟩
  simp only [RoundLaw.ordinary,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [Finset.expect_comm]
  simp_rw [← RoundLaw.reverse]
  rw [← expectation_const_mul]
  exact Mini.Remix.Roll.Wet.supported μ fun f h ↦ fixed hq a b hab e V s f (hf _ h) z

theorem gate (hq : q = 8*h) (a b : Z) (hab : a ≠ b) (e : ℕ)
    (V : Map) (μ : ProbComp (Fin n → R))
    (hf : ∀ f ∈ support μ, ∀ j, (Mag (f j)).natAbs ≤ h/2) :
    ∃ r : R, failure a b (3*e) (run a b r V) μ ≤ 24 * risk a b e V μ := by
  have hh : 0 < h := by have hq' := NeZero.pos q; omega
  let _ : NeZero h := ⟨hh.ne'⟩
  obtain ⟨i,hi⟩ := LevelAverage.below ($ᵗ Coin)
    (fun i ↦ failure a b (3*e) (run a b (offset q i) V) μ)
  rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card] at hi
  refine ⟨_,hi.trans ?_⟩
  unfold failure risk
  rw [Finset.expect_comm,mul_expect]
  refine expect_le_expect fun s _ ↦ ?_
  rw [Finset.expect_comm]
  exact Finset.expect_le Finset.univ_nonempty fun z _ ↦ average hq a b hab e V μ hf s z

end

end FormalProof4FHE.LWE.GSWOneCircular.RandomPhase

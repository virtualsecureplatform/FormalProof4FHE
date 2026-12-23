import FormalProof4FHE.LWE.GSWOneCircularStoredParityHash
import FormalProof4FHE.LWE.GSWOneCircularMaskCellDimension

/-! # Boolean circuits for the two compressed-key recovery tests -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Gates
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Triangle.FreeMask.Extract (size shift)
open FormalProof4FHE.BlockBinary
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

section Rows
variable {q n d m w : ℕ} [NeZero q]
local notation "V" => Fin m → ZMod q
local notation "U" => Fin d → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) d m
local notation "Mat" => Matrix (Fin n) (Fin m) (ZMod q)

def coins (χ : ProbComp (ZMod q)) (i j : Fin n) : ProbComp ((Fin d → ZMod q) × V) :=
  if j = i then pure (0,0)
  else if j.val < i.val then do
    let y ← $ᵗ V
    return (0,y)
  else do
    let u ← $ᵗ U
    let e ← ProbComp.sampleIID m χ
    return (u,e)

def row (i j : Fin n) (b : U) (x : Raw) (r : U × V) : V :=
  if j = i then b ᵥ* x.1 + x.2
  else if j.val < i.val then r.2
  else r.1 ᵥ* x.1 + r.2

def rows (i : Fin n) (b : U) (r : Fin n → U × V) (x : Raw) : Mat :=
  Matrix.of fun j ↦ row i j b x (r j)

theorem draw (χ : ProbComp (ZMod q)) (i : Fin n) (b : U) (x : Raw) :
    sampleRowMatrix n m (fun j ↦ if j = i then pure (b ᵥ* x.1 + x.2)
      else if j.val < i.val then $ᵗ V else realMaskRow x.1 χ) =
    (fun r ↦ rows i b r x) <$> Fin.mOfFn n (coins χ i) := by
  have he (j : Fin n) :
      (if j = i then pure (b ᵥ* x.1 + x.2) else if j.val < i.val then $ᵗ V
        else realMaskRow x.1 χ) = row i j b x <$> coins χ i j := by
    unfold coins row
    split <;> simp [*,monad_norm]
    split <;> simp [*,realMaskRow,monad_norm]
  unfold sampleRowMatrix
  simp_rw [he]
  rw [← FiniteProduct.map_fin_mOfFn]
  rw [Functor.map_map]
  rfl

def dotCost (d w a : ℕ) := d * ((a + w * (2 * adder w)) + adder w)

variable {X : Type} {S : Signals X} {a : ℕ}

theorem linear (hq : q = 2^w) (A : X → Mat)
    (ha : ∀ i j, Has S w (fun x ↦ A x i j) a) (u : Fin n → ZMod q) (j : Fin m) :
    Has S w (fun x ↦ (u ᵥ* A x) j) (dotCost n w a) := by
  have h := sum hq (fun i x ↦ u i * A x i j)
    (fun i ↦ times hq (ha i j) (u i)) Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at h
  exact h

def rowCost (d w : ℕ) := dotCost d w 0 + 0 + adder w

theorem shifted (hq : q = 2^w) (u : U) (y : Raw → V)
    (hy : ∀ j, Has (batch q d m w) w (fun x ↦ y x j) 0) (j : Fin m) :
    Has (batch q d m w) w (fun x : Raw ↦ (u ᵥ* x.1 + y x) j) (rowCost d w) := by
  exact plus hq (linear hq (fun x : Raw ↦ x.1) input.mask u j) (hy j)

theorem rows_size (hq : q = 2^w) (i : Fin n) (b : U) (r : Fin n → U × V)
    (j : Fin n) (l : Fin m) :
    Has (batch q d m w) w (fun x : Raw ↦ rows i b r x j l) (rowCost d w) := by
  simp only [rows,of_apply,row]
  by_cases h : j = i
  · simp only [h,ite_true]
    exact shifted hq b Prod.snd input.body l
  simp only [h,ite_false]
  by_cases ht : j.val < i.val
  · simp only [ht,ite_true]
    exact (constant _).budget (Nat.zero_le _)
  simp only [ht,ite_false]
  exact shifted hq (r j).1 (fun _ ↦ (r j).2) (fun _ ↦ constant _) l

end Rows

section Native
variable (k : ℕ) (f : Guess k) {a : ℕ}
local notation "N" => dimension k
local notation "D" => size k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "AType" => Matrix (Fin N) (Fin M) R
local notation "CType" => Matrix (Fin N) (Fin D) R
local notation "Raw" => BatchTranscript R D M
local notation "U" => Fin D → R
local notation "W" => width k
local notation "S" => batch (modulus k) D M W

def perWord (n d w : ℕ) := rowCost d w + dotCost n w (rowCost d w) + 2*adder w
def gates (n d m w a : ℕ) := (n+1)*m*w*perWord n d w + n*(a+1+1)

def outcome (s : Secret k) (e : Body k) (A : AType) (b : Body k) :=
  decide (f (storeTranscript (native k)
    (A,b + e + signal (native k) (publicSamples k) s)) = s)

theorem verify (hf : ∀ i, Builds (Circuit.wires k) {fun x ↦ f x i} a)
    (s : Secret k) : Builds (Circuit.wires k) {fun x ↦ decide (f x = s)} (N*(a+1+1)) := by
  have he := IntervalCover.Circuit.Gates.Validation.every
    (fun i x ↦ f x i = s i)
    (fun i ↦ combine (hf i) (.constant _ (s i)) (fun u v ↦ decide (u = v)))
  rw [Fintype.card_fin,add_zero] at he
  exact he

theorem build (hf : ∀ i, Builds (Circuit.wires k) {fun x ↦ f x i} a)
    (s : Secret k) (e : Body k) (A : Raw → AType) (b : Raw → Body k)
    (ha : ∀ i j, Has S W (fun x ↦ A x i j) (rowCost D W))
    {t : ℕ} (hb : ∀ j, Has S W (fun x ↦ b x j) t)
    (ht : t ≤ rowCost D W + dotCost N W (rowCost D W)) :
    Builds S {fun x ↦ outcome k f s e (A x) (b x)} (gates N D M W a) := by
  have hq : modulus k = 2^W := by unfold modulus; rfl
  let F := fun x : Raw ↦ (A x,b x + e + signal (native k) (publicSamples k) s)
  have hv : BatchSize S W F (perWord N D W) := by
    constructor
    · intro i j
      exact (ha i j).budget (by unfold perWord; omega)
    · intro j
      exact (plus hq (plus hq (hb j) (constant (e j)))
        (constant (signal (native k) (publicSamples k) s j))).budget (by unfold perWord; omega)
  let G := fun x ↦ storeTranscript (native k) (n := N) (p := publicSamples k) (F x)
  have hp : pull G (Circuit.wires k) = pull F (batch (modulus k) N M W) := by
    unfold Circuit.wires stored pull G
    rw [Set.image_image]
    simp only [Function.comp_def,readView_storeTranscript]
  have h := (verify k f hf s).subst G
  rw [hp,show pull G {fun x ↦ decide (f x = s)} =
    {fun x ↦ decide (f (G x) = s)} from Set.image_singleton] at h
  exact .series (bundle hv) h


local instance dim_ne (j : ℕ) : NeZero (dimension j) :=
  ⟨by have := dimension_ge j; omega⟩

abbrev Tape (k : ℕ) := (Fin (size k) → ZMod (modulus k)) × Fin (dimension k) ×
  (Fin (dimension k) → (Fin (size k) → ZMod (modulus k)) × Body k) × Secret k × Body k

def toss : ProbComp (Tape k) := do
  let b ← $ᵗ U
  let i ← $ᵗ Fin N
  let r ← Fin.mOfFn N (coins (d := D) (m := M) (narrow k) i)
  let s ← $ᵗ Secret k
  let e ← ProbComp.sampleIID M (fresh k)
  return (b,i,r,s,e)

def play (t : Tape k) (x : Raw) :=
  let A := rows t.2.1 t.1 t.2.2.1 x
  let s := t.2.2.2.1
  outcome k f s t.2.2.2.2 A (binaryEmbed s ᵥ* A)

theorem row_law :
    Lossy.test k f = fun x ↦ toss k >>= fun t ↦ pure (play k f t x) := by
  funext x
  simp only [Lossy.test,shift,randomRowHybridReduction,rowHybridReduction,draw,
    map_eq_bind_pure_comp,Function.comp_def,driver,check,toss,play,outcome,bind_assoc,pure_bind]

theorem row_mixture (hf : ∀ i, Builds (Circuit.wires k) {fun x ↦ f x i} a) :
    Mixture S (Lossy.test k f) (gates N D M W a) := by
  rw [row_law]
  apply of_coins
  rintro ⟨b,i,r,s,e⟩
  have hq : modulus k = 2^W := by unfold modulus; rfl
  have ha := rows_size hq i b r
  exact build k f hf s e (rows i b r) (fun x ↦ binaryEmbed s ᵥ* rows i b r x)
    ha (linear hq _ ha _) (Nat.le_add_left _ _)

abbrev Other (k : ℕ) := (Fin (size k) → ZMod (modulus k)) ×
  Matrix (Fin (dimension k)) (Fin (size k)) (ZMod (modulus k)) ×
  Matrix (Fin (dimension k)) (Fin (count k)) (ZMod (modulus k)) × Secret k × Body k

def sample : ProbComp (Other k) := do
  let b ← $ᵗ U
  let C ← $ᵗ CType
  let E ← matrixErrorSampler N M (narrow k)
  let s ← $ᵗ Secret k
  let e ← ProbComp.sampleIID M (fresh k)
  return (b,C,E,s,e)

def run (t : Other k) (x : Raw) :=
  outcome k f t.2.2.2.1 t.2.2.2.2 (t.2.1 * x.1 + t.2.2.1) (t.1 ᵥ* x.1 + x.2)

theorem independent_law :
    shift (Hash.observe k f) = fun x ↦ sample k >>= fun t ↦ pure (run k f t x) := by
  funext x
  simp only [shift,Hash.observe,Hash.finish,check,sample,run,outcome,bind_assoc,pure_bind]

theorem independent_mixture (hf : ∀ i, Builds (Circuit.wires k) {fun x ↦ f x i} a) :
    Mixture S (shift (Hash.observe k f)) (gates N D M W a) := by
  rw [independent_law]
  apply of_coins
  rintro ⟨b,C,E,s,e⟩
  have hq : modulus k = 2^W := by unfold modulus; rfl
  refine build k f hf s e (fun x ↦ C * x.1 + E) (fun x ↦ b ᵥ* x.1 + x.2)
    ?_ (shifted hq b Prod.snd input.body) (Nat.le_add_right _ _)
  intro i j
  exact shifted hq (C i) (fun _ ↦ E i) (fun _ ↦ constant _) j

end Native

open GSWQuadraticPreimage Tangent

theorem padded {q d m w b : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
    (A : BatchTranscript (ZMod q) d m → ProbComp Bool)
    (ha : Mixture (batch q d m w) A b) :
    ∃ f : BatchTranscript (ZMod q) d (m+m) → Bool,
      Builds (batch q d (m+m) w) {f} b ∧
      LearningWithErrors.realAdvantage (binary d m χ) A ≤
        LearningWithErrors.realAdvantage (binary d (m+m) χ) (fun x ↦ pure (f x)) := by
  let L := binary d m χ
  obtain ⟨f,hf,he⟩ := fix A ha (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  let suffix := fun x ↦ (splitEquiv (ZMod q) d m m x).2
  refine ⟨f ∘ suffix,?_,?_⟩
  · have hw : Builds (batch q d (m+m) w) (pull suffix (batch q d m w)) 0 := by
      apply Builds.wires
      rintro _ ⟨_,⟨⟨i,j,t⟩,rfl⟩,rfl⟩
      cases i with
      | none => exact ⟨(none,Fin.natAdd m j,t),rfl⟩
      | some i => exact ⟨(some i,Fin.natAdd m j,t),rfl⟩
    have hh := hf.subst suffix
    rw [show pull suffix {f} = {f ∘ suffix} from Set.image_singleton] at hh
    exact (Builds.series hw hh).budget (by omega)
  · rw [advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
    rw [← Joint.right (m := m) χ (fun x ↦ pure (f x))] at he
    exact he

noncomputable def budget (B : Polynomial ℕ) : Polynomial ℕ :=
  let t := Polynomial.X + 1
  let n := 2 * t^5
  let d := t^3
  let w := t^2
  let a := w * (4*w + 2)
  let r := d * ((0 + w * (2*a)) + a) + 0 + a
  let v := r + n * ((r + w * (2*a)) + a) + 2*a
  (n+1)*rowPolynomial*w*v + n*(B+1+1)

theorem budget_eval (B : Polynomial ℕ) (k : ℕ) :
    (budget B).eval k = gates (dimension k) (size k) (count k) (width k) (B.eval k) := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension,RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension,binaryDimension]
  unfold gates perWord rowCost dotCost adder width size
  simp only [budget,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,
    Polynomial.eval_X,Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,
    rowPolynomial_eval,hn,scale,count]

abbrev ShortBatch (k : ℕ) := BatchTranscript (ZMod (modulus k)) (size k) (count k)

theorem discharge (hl : Hard size) (B : Polynomial ℕ)
    (A : ∀ k, ShortBatch k → ProbComp Bool)
    (h : ∀ k, Mixture (batch (modulus k) (size k) (count k) (width k)) (A k)
      (gates (dimension k) (size k) (count k) (width k) (B.eval k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (LearningWithErrors.realAdvantage (binary (size k) (count k) (narrow k)) (A k))) := by
  choose f hf hu using fun k ↦ padded (narrow k) (A k) (h k)
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal (hu k)) ?_
  apply hl (budget B) f
  intro k
  rw [budget_eval]
  exact hf k

/-- One binary LWE circuit assumption suffices for both tests and native hardness. -/
theorem circular_iff (hd : Hard size) :
    Circular ↔ ∀ (B : Polynomial ℕ) (F : ∀ k, Guess k),
      (∀ k i, Builds (Circuit.wires k) {fun x ↦ F k x i} (B.eval k)) →
      negligible (fun k ↦ ENNReal.ofReal (Hash.gap k (F k))) := by
  have hn := Clique.Direct.MaskCell.Block.Dimension.raise_dimension
    (r := size) Clique.Direct.Reorder.Block.fits hd
  apply Hash.circular_iff_gap hn
  intro B F hf
  exact ⟨discharge hd B (fun k ↦ Lossy.test k (F k)) (fun k ↦ row_mixture k _ (hf k)),
    discharge hd B (fun k ↦ shift (Hash.observe k (F k))) (fun k ↦ independent_mixture k _ (hf k))⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Lossy.Gates

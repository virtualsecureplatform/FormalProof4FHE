import FormalProof4FHE.LWE.GSWOneCircularHelperEntropyScore

/-! # Circuit cost of lifting the compressed experiment -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FormalProof4FHE.BlockBinary

section

variable {n d r m q u v : ℕ} [NeZero q] [NeZero u] [NeZero v]
local notation "M" => Matrix (Fin n) (Fin m)
local notation "R" => ZMod q
local notation "U" => ZMod u
local notation "V" => ZMod v

open Affine.Lossy.Gates (rows_size rows rowCost dotCost linear draw coins)
variable {l w a b : ℕ}
local notation "Table" => BatchTranscript R n m
local notation "Raw" => BatchTranscript V d r
local notation "Mask" => Matrix (Fin n) (Fin r) V
local notation "Source" => batch v d r w
local notation "Dest" => batch q n m (l+w)
local notation "Outcome" => Bits n → Table → Bool
local notation "Key" => Fin d → V
local notation "Seed" => Fin n → ((Fin d → V) × (Fin r → V))

omit [NeZero q] [NeZero v] in
theorem join_has {X : Type} {S : Signals X} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (z : U) {f : X → V} (hf : Has S w f a) :
    Has S (l+w) (fun x ↦ (z.val:R) + ((u*(f x).val : ℕ) : R)) a := by
  have hp : q = 2^(l+w) := by rw [pow_add,← hu,← hv,hq]
  have hd := (constant (S := S) (w := l) z).parallel hf
  rw [zero_add] at hd
  refine (Builds.series hd (n := 0) (Builds.wires ?_)).budget (Nat.add_zero a).le
  rintro _ ⟨j,rfl⟩
  have ht (y : V) :
      (word (l+w) ((z.val:R) + ((u*y.val : ℕ) : R))).getLsbD j.val =
        if j.val < l then z.val.testBit j.val else y.val.testBit (j.val-l) := by
    simp only [word,BitVec.getLsbD_ofNat,decide_eq_true j.isLt,Bool.true_and,
      ← Nat.cast_add,ZMod.val_natCast,hp,Nat.testBit_mod_two_pow]
    rw [Nat.add_comm,show u*y.val = 2^l*y.val by rw [hu],
      Nat.testBit_two_pow_mul_add _ (z.val_lt.trans_eq hu)]
  by_cases hj : j.val < l
  · left
    refine ⟨⟨j.val,hj⟩,?_⟩
    funext x
    dsimp only
    rw [ht,ite_eq_left hj]
    simp only [word,BitVec.getLsbD_ofNat,decide_eq_true hj,Bool.true_and]
  right
  have hl : j.val-l < w := by omega
  refine ⟨⟨j.val-l,hl⟩,?_⟩
  funext x
  dsimp only
  rw [ht,ite_eq_right hj]
  simp only [word,BitVec.getLsbD_ofNat,decide_eq_true hl,Bool.true_and]

omit [NeZero q] [NeZero v] in
theorem expand_has {X : Type} {S : Signals X} (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (c : M U) (h : Recycle.Coins r m) (A : X → Mask)
    (ha : ∀ i j, Has S w (fun x ↦ A x i j) a) (i : Fin n) (j : Fin m) :
    Has S (l+w) (fun x ↦ expand q c h (A x) i j) (r*(a+adder w)) := by
  let f (t : Fin r) (x : X) := if h j t then A x i t else 0
  have hf (t : Fin r) : Has S w (f t) a := by
    unfold f
    cases h j t
    · exact (constant _).budget (Nat.zero_le _)
    · exact ha i t
  have hs := sum hv f hf Finset.univ
  rw [Finset.card_univ,Fintype.card_fin] at hs
  convert join_has hu hv hq (c i j) hs using 1
  funext x
  change ((c i j).val:R) + ↑(u * ((∑ t, if h j t then (fun i ↦ A x i t) else 0) i).val) = _
  simp only [Finset.sum_apply,ite_apply,Pi.zero_apply,f]

def totalCost (n d r m w w' a : ℕ) :=
  let b := r * (Affine.Lossy.Gates.rowCost d w + adder w)
  (n+1)*m*w'*(b + dotCost n w' b + adder w') + a

theorem check_gates (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (c : M U) (h : Recycle.Coins r m) (i : Fin n) (z : Key) (t : Seed)
    (s : Bits n) (e : Fin m → R) {F : Outcome}
    (hf : Builds Dest {F s} a) :
    Builds Source {(fun x : Raw ↦
      let A := expand q c h (rows i z t x)
      F s (A,binaryEmbed s ᵥ* A + e))} (totalCost n d r m w (l+w) a) := by
  let A := fun x : Raw ↦ expand q c h (rows i z t x)
  let X := fun x ↦ (A x,binaryEmbed s ᵥ* A x + e)
  let b := r * (Affine.Lossy.Gates.rowCost d w + adder w)
  have hm := expand_has hu hv hq c h (rows i z t) (rows_size hv i z t)
  have hp : q = 2^(l+w) := by rw [pow_add,← hu,← hv,hq]
  have hb : BatchSize Source (l+w) X (b + dotCost n (l+w) b + adder (l+w)) := by
    constructor
    · intro u' j
      exact (hm u' j).budget (by unfold b; omega)
    · intro j
      exact (plus hp (linear hp A hm (binaryEmbed s) j) (constant (e j))).budget (by unfold b; omega)
  simpa only [pull,Set.image_singleton] using! (bundle hb).series (hf.subst X)

variable [NeZero n]

theorem mixture (hu : u = 2^l) (hv : v = 2^w) (hq : q = u*v)
    (χ : ProbComp R) (η : ProbComp V)
    (c : M U) (h : Recycle.Coins r m) {F : Outcome} (hf : ∀ s, Builds Dest {F s} a) :
    Mixture Source (rowTest d χ η F c h) (totalCost n d r m w (l+w) a) := by
  let P : ProbComp ((Key) × Fin n × (Seed) × Bits n × (Fin m → R)) := do
    let z ← $ᵗ (Key)
    let i ← $ᵗ Fin n
    let t ← Fin.mOfFn n (coins (d := d) (m := r) η i)
    let s ← $ᵗ Bits n
    let e ← ProbComp.sampleIID m χ
    return (z,i,t,s,e)
  let f := fun (p : (Key) × Fin n × (Seed) × Bits n × (Fin m → R)) (x : Raw) ↦
    let A := expand q c h (rows p.2.1 p.1 p.2.2.1 x)
    let s := p.2.2.2.1
    F s (A,binaryEmbed s ᵥ* A + p.2.2.2.2)
  have htest : rowTest d χ η F c h = fun x ↦ P >>= fun p ↦ pure (f p x) := by
    funext x
    simp only [rowTest,Triangle.FreeMask.Extract.shift,randomRowHybridReduction,
      rowHybridReduction,draw,map_eq_bind_pure_comp,Function.comp_def,driver,P,f,
      bind_assoc]
    rfl
  rw [htest]
  apply of_coins P f
  rintro ⟨z,i,t,s,e⟩
  exact check_gates hu hv hq c h i z t s e (hf s)

end

/-! ## Using the native binary LWE assumption at a smaller parameter -/

section

open Mini.Remix
open Tangent.Clique.Direct.Flip.Original (size size_eq)
variable (k : ℕ)
local notation "N" => dimension k
local notation "R" => ZMod (modulus k)
local notation "Src" => batch (modulus k) (dimension k) (count k) (width k)
local notation "Index" => atRoot k
local notation "D" => dimension (atRoot k)
local notation "Small" => modulus (atRoot k)
local notation "M" => (count (atRoot k)+count (atRoot k))
local notation "Table" => BatchTranscript R N (count k)
local notation "Outcome" => Bits N → Table → Bool

open Affine.Lossy.Gates (dotCost)
noncomputable def work (J : Polynomial ℕ) :=
  let w : Polynomial ℕ := (Polynomial.X+1)^2
  let a := w*(4*w+2)
  let row := size*((0+w*(2*a))+a)+0+a
  let b := (rowPolynomial+rowPolynomial)*(row+a)
  (size+1)*rowPolynomial*w*(b+size*((b+w*(2*a))+a)+a)+J

theorem work_eval (J : Polynomial ℕ) :
    (work J).eval k = totalCost N N (count k+count k) (count k) (width k) (width k) (J.eval k) := by
  simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_zero,Polynomial.eval_ofNat,size_eq,rowPolynomial_eval]
  rfl

theorem work_bound (J : Polynomial ℕ) (h : Index ≤ k) :
    totalCost N D M (count k) (width Index) (width k) (J.eval k) ≤
      ((work J).comp (Polynomial.X^2)).eval Index := by
  have hc : count Index ≤ count k := by
    simpa only [rowPolynomial_eval] using poly_mono rowPolynomial h
  have hn : D ≤ N := by simpa only [size_eq] using poly_mono size h
  have hw : width Index ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ h) _
  rw [Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X]
  refine le_trans ?_ (poly_mono (work J) (show k ≤ Index^2 by have := square_bound k; omega))
  rw [work_eval]
  dsimp only [totalCost,Affine.Lossy.Gates.rowCost,dotCost,adder]
  gcongr

def padding (k : ℕ) := 2 ^ (width k - width (atRoot k))

instance padding_ne (k : ℕ) : NeZero (padding k) := ⟨by unfold padding; positivity⟩
local instance dimension_ne (j : ℕ) : NeZero (dimension j) :=
  ⟨by have := dimension_ge j; omega⟩

theorem modulus_split (hk : Index ≤ k) : modulus k = padding k * Small := by
  have hw : width Index ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  unfold padding modulus
  rw [← pow_add]
  unfold width at *
  rw [Nat.sub_add_cancel hw]

theorem comparison (J : Polynomial ℕ) (hk : Index ≤ k) {F : Outcome}
    (hf : ∀ s, Builds Src {F s} (J.eval k)) (c : Matrix (Fin N) (Fin (count k)) (ZMod (padding k)))
    (h : Recycle.Coins M (count k)) :
    ∃ f : Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Input dimension Index → Bool,
      Builds (inputs dimension Index) {f} (((work J).comp (Polynomial.X^2)).eval Index) ∧
      LearningWithErrors.realAdvantage (binary D M (narrow Index))
        (rowTest D (fresh k) (narrow Index) F c h) ≤ cost dimension Index f := by
  have hw : width Index ≤ width k := Nat.pow_le_pow_left (Nat.succ_le_succ hk) _
  have hm := mixture (l := width k - width Index) (w := width Index) rfl
    (show Small = 2 ^ width Index by unfold modulus; rfl) (modulus_split k hk)
    (d := D) (fresh k) (narrow Index) c h (F := F) (a := J.eval k)
    (by rw [Nat.sub_add_cancel hw]; exact hf)
  rw [Nat.sub_add_cancel hw] at hm
  let L := binary D M (narrow Index)
  obtain ⟨f,hf',he⟩ := fix _ hm (LearningWithErrors.distr L) (LearningWithErrors.uniformDistr L)
  refine ⟨f,hf'.budget (work_bound k J hk),?_⟩
  rw [cost,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  exact he

theorem row_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ δ : ℕ → ℝ, negligible (fun j ↦ ENNReal.ofReal (δ j)) ∧
      ∀ᶠ j in atTop, ∀ F : Bits (dimension j) →
        BatchTranscript (ZMod (modulus j)) (dimension j) (count j) → Bool,
        (∀ s, Builds (batch (modulus j) (dimension j) (count j) (width j)) {F s} (J.eval j)) →
        ∀ (c : Matrix (Fin (dimension j)) (Fin (count j)) (ZMod (padding j)))
          (h : Recycle.Coins (count (atRoot j)+count (atRoot j)) (count j)),
          LearningWithErrors.realAdvantage
            (binary (dimension (atRoot j)) (count (atRoot j)+count (atRoot j)) (narrow (atRoot j)))
            (rowTest (dimension (atRoot j)) (fresh j) (narrow (atRoot j)) F c h) ≤ δ j := by
  let P := (work J).comp (Polynomial.X^2)
  choose G hg hm using fun j ↦ Amplify.best_circuit j dimension (P.eval j)
  refine ⟨_,index_negligible (hl P G hg),?_⟩
  filter_upwards [smaller] with j hj
  intro F hf c h
  obtain ⟨f,hf',ht⟩ := comparison j J hj hf c h
  exact ht.trans (hm (atRoot j) f hf')

end

end FormalProof4FHE.LWE.GSWOneCircular.HelperEntropy

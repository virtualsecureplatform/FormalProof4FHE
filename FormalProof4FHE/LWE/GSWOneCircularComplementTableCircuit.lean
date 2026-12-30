import FormalProof4FHE.LWE.GSWOneCircularSecretGainSecurity

/-! # Embedding an ordinary LWE table under two correlated copies of a secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.ComplementTable
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open FreeSet (aux)
open OnePairPhase (Cost)
open BoundedMoment
open Parity (combine)

open FirstMask (draw)
open Finset

/-! ## Embedding a binary secret into two correlated copies with fresh masks -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Ys" => Fin (Nat.choose (aux k) 2) → ZMod (modulus (FreeSet.index k))
local notation "Tr" => IntervalTriangle.Table k
local notation "I" => Fin (aux k)
local notation "fresh" s:arg => Tangent.Twin.fixed
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k)) (Nat.choose (aux k) 2) s
local notation "errs" => ProbComp.sampleIID (Nat.choose (aux k) 2)
  (UniformInterval.draw (modulus (FreeSet.index k)) (WideCenter.radius k))
local notation "J" => Fin (aux k + aux k)
local notation "Big" => Bits (aux k + aux k)
local notation "Long" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2)
local notation "LA" => Restriction.Masks (modulus (FreeSet.index k)) (aux k + aux k)
  (Nat.choose (aux k) 2)
local notation "Mix" => (Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)
local notation "A₁" => Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))

def join {α : Type} (e : Mix) (x y : I → α) : J → α :=
  Sum.elim x y ∘ e.symm

theorem inl {α : Type} (e : Mix) (x y : I → α) (i : I) :
    join k e x y (e (Sum.inl i)) = x i := by simp [join]

theorem inr {α : Type} (e : Mix) (x y : I → α) (i : I) :
    join k e x y (e (Sum.inr i)) = y i := by simp [join]

theorem split {α : Type} (e : Mix) (z : J → α) :
    join k e (fun i ↦ z (e (Sum.inl i))) (fun i ↦ z (e (Sum.inr i))) = z := by
  funext l
  obtain ⟨i,rfl⟩ := e.surjective l
  cases i <;> simp only [inl,inr]

def key (r : Ks) (e : Mix) (s : Ks) : Big := join k e s (combine s r)

def extend (r : Ks) (e : Mix) (A B : As) : LA :=
  Matrix.of fun i ↦ join k e (fun l ↦ (A-B) l) (fun l ↦ (ShiftSecret.rows r B) l) i

def left (e : Mix) (A : LA) : As := Matrix.of fun i ↦ A (e (Sum.inl i))

def right (e : Mix) (A : LA) : As := Matrix.of fun i ↦ A (e (Sum.inr i))

theorem left_eq (r : Ks) (e : Mix) (A B : As) : left k e (extend k r e A B) = A-B := by
  ext i j
  simp only [left,extend,Matrix.of_apply,inl]

theorem right_eq (r : Ks) (e : Mix) (A B : As) :
    right k e (extend k r e A B) = ShiftSecret.rows r B := by
  ext i j
  simp only [right,extend,Matrix.of_apply,inr]

def masks (r : Ks) (e : Mix) : (As × As) ≃ LA where
  toFun C := extend k r e C.1 C.2
  invFun A := (left k e A + ShiftSecret.rows r (right k e A),ShiftSecret.rows r (right k e A))
  left_inv C := by
    dsimp only
    rw [right_eq,left_eq,ShiftSecret.twice r _,sub_add_cancel]
  right_inv A := by
    dsimp only
    unfold extend
    rw [add_sub_cancel_right,ShiftSecret.twice r _]
    ext i j
    exact congrFun (congrFun (split k e (fun i ↦ A i)) i) j

def send (r : Ks) (e : Mix) (B : As) (X : Tr) : Long :=
  (extend k r e X.1 B, X.2 - binaryEmbed r ᵥ* B)

theorem product (r : Ks) (e : Mix) (s : Ks) (Z : A₁) :
    binaryEmbed (key k r e s) ⬝ᵥ Z =
      binaryEmbed s ⬝ᵥ (fun i ↦ Z (e (Sum.inl i))) +
      binaryEmbed (combine s r) ⬝ᵥ (fun i ↦ Z (e (Sum.inr i))) := by
  unfold dotProduct
  rw [← Equiv.sum_comp e,Fintype.sum_sum_type]
  simp only [binaryEmbed,key,inl,inr]

theorem draws (r : Ks) (e : Mix) (s : Ks) (A B : As) (f : Ys) :
    send k r e B (draw s f A) = draw (key k r e s) f (masks k r e (A,B)) := by
  refine Prod.ext rfl ?_
  have ht : binaryEmbed (key k r e s) ᵥ* extend k r e A B =
      binaryEmbed s ᵥ* (A-B) + binaryEmbed (combine s r) ᵥ* ShiftSecret.rows r B := by
    funext j
    simp only [vecMul,product,extend,Matrix.of_apply,inl,inr,Pi.add_apply]
  change binaryEmbed s ᵥ* A + f - binaryEmbed r ᵥ* B =
    binaryEmbed (key k r e s) ᵥ* extend k r e A B + f
  rw [ht,ShiftSecret.dot,vecMul_sub]
  abel

theorem law (r : Ks) (e : Mix) (s : Ks) (G : Long → ℝ) :
    (𝔼 B : As, expectation (fresh s) fun X ↦ G (send k r e B X)) =
      expectation (fresh (key k r e s)) G := by
  simp only [Tangent.Twin.fixed,SeedTransform.bind,expectation_pure,
    SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card]
  rw [expect_comm]
  refine (NativePad.avg_prod (fun C : As × As ↦ expectation errs fun f ↦
    G (send k r e C.2 (draw s f C.1)))).symm.trans ?_
  refine Fintype.expect_equiv (masks k r e) _ _ fun C ↦ ?_
  exact congrArg (expectation errs) (funext fun f ↦ congrArg G (draws k r e s C.1 C.2 f))

end

/-! ## Folding a row back to the original secret -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "Row" => (Fin (aux k) → ZMod (modulus (FreeSet.index k))) × ZMod (modulus (FreeSet.index k))
local notation "Map" => IntervalTriangle.Table k → (Fin (aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "mag" => LatticeCrypto.centeredRepr
local notation "φ" => BinaryGate.phase k
local notation "Big" => Bits (aux k + aux k)
local notation "Mix" => (Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)
local notation "LRow" => (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "A₀" => Fin (aux k) → ZMod (modulus (FreeSet.index k))

def phase (t : Big) (Y : LRow) := Y.2 - binaryEmbed t ⬝ᵥ Y.1

def head (e : Mix) (Y : LRow) : A₀ := fun i ↦ Y.1 (e (Sum.inl i))

def tailRow (e : Mix) (Y : LRow) : Row := (fun i ↦ Y.1 (e (Sum.inr i)),Y.2)

def fold (r : Ks) (e : Mix) (Y : LRow) : Row :=
  (head k e Y,0) + LevelBit.restore k r (tailRow k e Y)

theorem fold_phase (r : Ks) (e : Mix) (s : Ks) (Y : LRow) :
    φ s (fold k r e Y) = phase k (key k r e s) Y := by
  calc
    _ = φ s (LevelBit.restore k r (tailRow k e Y)) - binaryEmbed s ⬝ᵥ head k e Y := by
      simp only [fold,BinaryGate.phase,Prod.snd_add,Prod.fst_add,zero_add,dotProduct_add]
      abel
    _ = _ := by
      rw [LevelBit.phase_restore,phase,product]
      simp only [BinaryGate.phase,tailRow]
      abel

def run (r : Ks) (e : Mix) (B : As) (V : VRow) : Map :=
  fun X ↦ fold k r e (V (send k r e B X))

theorem output (r : Ks) (e : Mix) (B : As) (V : VRow) (s : Ks) (X : Tr) :
    SecretGain.value k (run k r e B V) s X =
      mag (phase k (key k r e s) (V (send k r e B X))) := by
  rw [SecretGain.value,run,fold_phase]

end

/-! ## Accounting for the input enlargement and output folding -/

section

variable (k : ℕ)
local notation "Ks" => Bits (aux k)
local notation "As" => Restriction.Masks (modulus (FreeSet.index k)) (aux k) (Nat.choose (aux k) 2)
local notation "Tr" => IntervalTriangle.Table k
local notation "d" => aux k
local notation "n" => Nat.choose (aux k) 2
local notation "w" => width (FreeSet.index k)
local notation "p" => modulus (FreeSet.index k)
local notation "W" => IntervalTriangle.signals k
local notation "R" => ZMod (modulus (FreeSet.index k))
local notation "J" => Fin (aux k + aux k)
local notation "Long" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2)
local notation "Mix" => (Fin (aux k) ⊕ Fin (aux k)) ≃ Fin (aux k + aux k)
local notation "VRow" => BatchTranscript (ZMod (modulus (FreeSet.index k))) (aux k + aux k)
  (Nat.choose (aux k) 2) → (Fin (aux k + aux k) → ZMod (modulus (FreeSet.index k))) ×
  ZMod (modulus (FreeSet.index k))
local notation "LW" => batch (modulus (FreeSet.index k)) (aux k + aux k)
  (Nat.choose (aux k) 2) (width (FreeSet.index k))

def Size (V : VRow) (m : ℕ) :=
  (∀ i, Has LW w (fun X ↦ (V X).1 i) m) ∧ Has LW w (fun X ↦ (V X).2) m

theorem input (r : Ks) (e : Mix) (B : As) :
    BatchSize W w (send k r e B) (adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have h : BatchSize W w (fun X : Tr ↦ X) 0 :=
    Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.input
  constructor
  · intro i j
    obtain ⟨a,rfl⟩ := e.surjective i
    rcases a with a|a
    · simp only [send,extend,Matrix.of_apply,inl,Matrix.sub_apply]
      simp only [sub_eq_add_neg]
      simpa only [zero_add] using! plus hp (h.mask a j) (constant (-B a j))
    simp only [send,extend,Matrix.of_apply,inr]
    exact (constant _).budget (Nat.zero_le _)
  intro l
  simp only [send,Pi.sub_apply]
  simp only [sub_eq_add_neg]
  simpa only [zero_add] using! plus hp (h.body l) (constant (-(binaryEmbed r ᵥ* B) l))

theorem apply_word {G : Tr → Long} {m l : ℕ} (hg : Builds W (pull G LW) m)
    {f : Long → R} (hf : Has LW w f l) : Has W w (fun X ↦ f (G X)) (m+l) := by
  have ht := hg.series (hf.subst G)
  simpa only [Has,pull,Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic.wires,
    ← Set.range_comp,Function.comp_def] using! ht

def routing (m : ℕ) := (d+d+1)*n*w*adder w + m

theorem charge (r : Ks) (e : Mix) (B : As) {V : VRow} {m : ℕ} (hv : Size k V m) :
    Cost k (run k r e B V) (routing k m + LevelBit.back k d (routing k m) + adder w) := by
  have hp : p = 2^w := by unfold modulus; rfl
  have ht := bundle (input k r e B)
  have he (j : J) := apply_word k ht (hv.1 j)
  have hu : Cost k (fun X ↦ tailRow k e (V (send k r e B X))) (routing k m) :=
    ⟨fun i ↦ he (e (Sum.inr i)),apply_word k ht hv.2⟩
  have hh := LevelBit.undo k r hu
  constructor
  · intro i
    exact plus hp (he (e (Sum.inl i))) (hh.1 i)
  simp only [run,fold,Prod.snd_add,zero_add]
  exact hh.2.budget (by omega)

noncomputable def work (P : Polynomial ℕ) : Polynomial ℕ :=
  let a := Tangent.Clique.Direct.Flip.Original.size
  let b := (Polynomial.X+1)^2
  let g := b*(4*b+2)
  let r := (a+a+1)*rowPolynomial*b*g + P
  r + ((a+1)*(r+g)+b*(2*g)) + g

theorem budget (P : Polynomial ℕ) :
    routing k (P.eval k) + LevelBit.back k d (routing k (P.eval k)) + adder w ≤
      (work P).eval k := by
  have hd := IntervalTriangle.room k
  have hn : n ≤ rowPolynomial.eval k := by
    rw [rowPolynomial_eval]
    exact IntervalOrdinary.length k
  have hw : w ≤ (k+1)^2 := (IntervalTriangle.widths k).2.2
  simp only [work,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,Polynomial.eval_ofNat,Tangent.Clique.Direct.Flip.Original.size_eq]
  unfold LevelBit.back scaleCost routing adder
  gcongr

theorem build (r : Ks) (e : Mix) (B : As) {V : VRow} (P : Polynomial ℕ)
    (hv : Size k V (P.eval k)) : Cost k (run k r e B V) ((work P).eval k) := by
  have ht := charge k r e B hv
  exact ⟨fun i ↦ (ht.1 i).budget (budget k P),ht.2.budget (budget k P)⟩

end

end FormalProof4FHE.LWE.GSWOneCircular.ComplementTable

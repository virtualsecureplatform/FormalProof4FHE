import FormalProof4FHE.LWE.GSWOneCircularTensorLeading

/-! # Absorbing approximate product relations using additional public columns -/

open Matrix
open scoped Classical BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Systematic
open Remix Frame.Uniform Assemble Leading

variable {q n m : ℕ}

def join (U : Sq q n) (C : Mask q n m) : Mask q n (n+m) :=
  (fromCols U C).submatrix id finSumFinEquiv.symm

def headBlock (C : Mask q n (n+m)) : Sq q n :=
  C.submatrix id (fun i ↦ finSumFinEquiv (.inl i))

def tailBlock (C : Mask q n (n+m)) : Mask q n m :=
  C.submatrix id (fun i ↦ finSumFinEquiv (.inr i))

theorem head_join (U : Sq q n) (C : Mask q n m) : headBlock (join U C) = U := by
  ext i j
  simp [headBlock,join]

theorem tail_join (U : Sq q n) (C : Mask q n m) : tailBlock (join U C) = C := by
  ext i j
  simp [tailBlock,join]

def pack (E : Rect n n) (X : Rect n m) (Y : Rect m n) (Z : Rect m m) : Rect (n+m) (n+m) :=
  (fromBlocks E X Y Z).submatrix finSumFinEquiv.symm finSumFinEquiv.symm

def size {a b : ℕ} (X : Rect a b) := ∑ i, ∑ j, (X i j).natAbs

theorem weight (E : Rect n n) (X : Rect n m) (Y : Rect m n) (Z : Rect m m) :
    mass (pack E X Y Z) = size E + size X + size Y + size Z := by
  unfold mass pack
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp_rw [show ∀ f : Fin (n+m) → ℕ, ∑ j, f j = ∑ j, f (finSumFinEquiv j) from
    fun f ↦ (Equiv.sum_comp finSumFinEquiv f).symm]
  simp [Fintype.sum_sum_type,size,Finset.sum_add_distrib,add_assoc,add_left_comm]

def castM (q : ℕ) {a b : ℕ} (X : Rect a b) := X.map (Int.castRingHom (ZMod q))

def value (C D : Mask q n m) (X : Rect n m) (Y : Rect m n) (Z : Rect m m) :=
  C * castM q Y + (castM q X + C * castM q Z) * Dᵀ

theorem equation (U V : Sq q n) (C D : Mask q n m)
    (E : Rect n n) (X : Rect n m) (Y : Rect m n) (Z : Rect m m)
    (he : castM q E + value C D X Y Z = 0) :
    valid (join U (U*C)) (join V (V*D)) (pack E X Y Z) := by
  have hh : fromCols (1 : Sq q n) C * (fromBlocks E X Y Z).map (Int.castRingHom (ZMod q)) *
      (fromCols (1 : Sq q n) D)ᵀ = 0 := by
    rw [Matrix.fromBlocks_map, fromCols_mul_fromBlocks, transpose_fromCols,
      fromCols_mul_fromRows, transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.one_mul]
    rw [add_assoc]
    exact he
  have hj (W : Sq q n) (B : Mask q n m) : fromCols W (W*B) = W * fromCols 1 B := by
    rw [mul_fromCols, Matrix.mul_one]
  unfold valid join pack
  rw [← Matrix.submatrix_map, Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_id_id, hj, hj, Matrix.transpose_mul]
  have ht := congrArg (fun W : Sq q n ↦ U * W * Vᵀ) hh
  simpa only [Matrix.mul_assoc, Matrix.zero_mul, Matrix.mul_zero] using ht

structure Proposal (n m : ℕ) where
  x : Rect n m
  y : Rect m n
  z : Rect m m

variable [NeZero q]

def residual (K : Pair q n m) (p : Proposal n m) :=
  (-value K.1 K.2 p.x p.y p.z).map LatticeCrypto.centeredRepr

def cost (K : Pair q n m) (p : Proposal n m) :=
  size (residual K p) + size p.x + size p.y + size p.z

def good (K : Pair q n m) (p : Proposal n m) (L : ℕ) :=
  (p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.z ≠ 0) ∧ cost K p ≤ L

def complete (K : Pair q n m) (p : Proposal n m) :=
  pack (residual K p) p.x p.y p.z

omit [NeZero q] in
theorem complete_ne (K : Pair q n m) (p : Proposal n m) (L : ℕ)
    (h : good K p L) : complete K p ≠ 0 := by
  intro he
  have hz (a b : Fin n ⊕ Fin m) :=
    congrArg (fun M : Rect (n+m) (n+m) ↦ M (finSumFinEquiv a) (finSumFinEquiv b)) he
  rcases h.1 with hx|hy|ht
  · apply hx
    ext i j
    simpa [complete,pack] using hz (.inl i) (.inr j)
  · apply hy
    ext i j
    simpa [complete,pack] using hz (.inr i) (.inl j)
  · apply ht
    ext i j
    simpa [complete,pack] using hz (.inr i) (.inr j)

def embed (U V : Sq q n) (K : Pair q n m) : Pair q n (n+m) :=
  (join U (U*K.1), join V (V*K.2))

omit [NeZero q] in
theorem complete_hit (K : Pair q n m) (p : Proposal n m) (L : ℕ) (h : good K p L)
    (U V : Sq q n) : hit (embed U V K) (complete K p) L := by
  refine ⟨complete_ne K p L h, equation U V _ _ _ _ _ _ ?_,?_⟩
  · have hr : castM q (residual K p) = -value K.1 K.2 p.x p.y p.z := by
      ext i j
      exact (LatticeCrypto.centeredRepr_intCast _).symm
    rw [hr,neg_add_cancel]
  · rw [complete,weight]
    exact h.2

noncomputable def recover (C : Mask q n (n+m)) : Mask q n m :=
  (headBlock C)⁻¹ * tailBlock C

omit [NeZero q] in
theorem recover_join (U : UnitsAt q n) (C : Mask q n m) :
    recover (join U.val (U.val * C)) = C := by
  rw [recover,head_join,tail_join,← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp U.isUnit),Matrix.one_mul]

variable (F : Pair q n m → Proposal n m)

noncomputable def solve (K : Pair q n (n+m)) :=
  let X := (recover K.1,recover K.2)
  complete X (F X)

def many (L P : ℕ) :=
  Fintype.card (Pair q n m) ≤ P * (Finset.univ.filter fun K ↦ good K (F K) L).card

theorem padding {d : ℕ} (hq : q = 2^d) (hd : 0 < d) (L P : ℕ) (h : many F L P) :
    frequent (solve F) L ((n+1)*(n+1)*P) := by
  let S := Finset.univ.filter fun K ↦ good K (F K) L
  let T := Finset.univ.filter fun K ↦ hit K (solve F K) L
  let src := (Finset.univ : Finset (UnitsAt q n × UnitsAt q n)) ×ˢ S
  let f (z : (UnitsAt q n × UnitsAt q n) × Pair q n m) :=
    embed z.1.1.val z.1.2.val z.2
  have hb : src.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn f
    · rintro ⟨⟨U,V⟩,K⟩ hz
      have hg := (Finset.mem_filter.mp (Finset.mem_product.mp hz).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simpa only [f,solve,embed,recover_join,Prod.mk.eta] using
        complete_hit K (F K) L hg U.val V.val
    · rintro ⟨⟨U,V⟩,C,D⟩ _ ⟨⟨U',V'⟩,C',D'⟩ _ he
      have h1 := congrArg (fun p ↦ headBlock p.1) he
      have h2 := congrArg (fun p ↦ headBlock p.2) he
      have h3 := congrArg (fun p ↦ recover p.1) he
      have h4 := congrArg (fun p ↦ recover p.2) he
      simp only [f,embed,head_join,recover_join] at h1 h2 h3 h4
      exact Prod.ext (Prod.ext (Units.ext h1) (Units.ext h2)) (Prod.ext h3 h4)
  simp only [src,Finset.card_product,Finset.card_univ,Fintype.card_prod] at hb
  have he : Fintype.card (Pair q n (n+m)) =
      Fintype.card (Sq q n) * Fintype.card (Sq q n) * Fintype.card (Pair q n m) := by
    rw [Fintype.card_prod, Fintype.card_prod]
    simp only [← Nat.card_eq_fintype_card, Matrix.card_matrix, Nat.card_fin, add_mul, pow_add]
    ring
  rw [frequent,he]
  have hh := fraction hq hd n
  refine (Nat.mul_le_mul (Nat.mul_le_mul hh hh) h).trans ?_
  refine le_trans ?_ (Nat.mul_le_mul_left ((n+1)*(n+1)*P) hb)
  unfold S
  ring_nf
  exact le_rfl

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)
open scoped ENNReal

noncomputable def dimPoly : Polynomial ℕ := 2 * (Polynomial.X+1)^5

theorem dim_eval (k : ℕ) : dimPoly.eval k = dimension k := by
  rw [dim_eq]
  simp [dimPoly,scale]

def resize {d : ℕ} (h : m = d) (G : Solver q n m) : Solver q n d := h ▸ G

theorem resized {d : ℕ} (h : m = d) (G : Solver q n m) (L P : ℕ)
    (hg : frequent G L P) : frequent (resize h G) L P := by
  subst d
  exact hg

variable (M P : Polynomial ℕ)
  (G : ∀ k, Pair (modulus k) (dimension k) (M.eval k) → Proposal (dimension k) (M.eval k))

noncomputable def padded (k : ℕ) :
    Solver (modulus k) (dimension k) ((dimPoly+M).eval k) :=
  resize (by rw [Polynomial.eval_add,dim_eval]) (solve (G k))

noncomputable def penalty : Polynomial ℕ := (dimPoly+1)*(dimPoly+1)*P

theorem rate (k : ℕ) (h : many (G k) (2^(k*k)) (P.eval k)) :
    frequent (padded M G k) (2^(k*k)) ((penalty P).eval k) := by
  simp only [penalty,Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one,dim_eval]
  apply resized
  exact padding _ (d := scale k ^ 2) (by unfold modulus; rfl)
    (by unfold scale; positivity) _ _ h

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, many (G k) (2^(k*k)) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (search (dimPoly+M) (penalty P) (padded M G))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Frame.Uniform.circular (dimPoly+M) (penalty P) (padded M G) D ?_ hz hc
  filter_upwards [hp] with k h
  exact rate M P G k h

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Systematic

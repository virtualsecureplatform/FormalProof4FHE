import FormalProof4FHE.LWE.GSWOneCircularTensorDivisor

/-! # A uniform public matrix target for the fresh GSW simulation -/

open Matrix
open scoped Classical BigOperators ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Target
open Remix Frame.Uniform Assemble Leading Systematic Divisor

variable {q n m : ℕ}

abbrev Input (q n m : ℕ) := Sq q n × Pair q n m

def extend (p : Proposal n m) : Proposal n (n+m) where
  x := (fromCols 1 p.x).submatrix id finSumFinEquiv.symm
  y := (fromRows 0 p.y).submatrix finSumFinEquiv.symm id
  z := pack 0 0 0 p.z

def attach (U : Sq q n) (a : Input q n m) : Pair q n (n+m) :=
  (join U a.2.1, join a.1ᵀ a.2.2)

def read (K : Pair q n (n+m)) : Input q n m :=
  ((headBlock K.2)ᵀ,tailBlock K.1,tailBlock K.2)

theorem read_attach (U : Sq q n) (a : Input q n m) :
    read (attach U a) = a := by
  simp [read,attach,head_join,tail_join]

theorem signal (U : Sq q n) (a : Input q n m) (p : Proposal n m) :
    value (attach U a).1 (attach U a).2 (extend p).x (extend p).y (extend p).z =
      a.1 + value a.2.1 a.2.2 p.x p.y p.z := by
  simp only [value,attach,join,extend,pack,castM,← Matrix.submatrix_map,
    Matrix.transpose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id,
    Matrix.add_mul]
  simp only [Matrix.fromBlocks_map, Matrix.fromRows_map, Matrix.fromCols_map,
    transpose_fromCols, transpose_transpose, fromCols_mul_fromBlocks,fromCols_mul_fromRows]
  have hz {i j : ℕ} : (0 : Rect i j).map (Int.castRingHom (ZMod q)) = 0 := by
    ext; simp
  have ho : (1 : Rect n n).map (Int.castRingHom (ZMod q)) = 1 := by
    ext; simp [Matrix.one_apply]
  simp only [hz,ho,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,Matrix.one_mul]
  abel

theorem amount (p : Proposal n m) :
    size (extend p).x + size (extend p).y + size (extend p).z =
      n + size p.x + size p.y + size p.z := by
  have hx : size (extend p).x = n + size p.x := by
    unfold size
    simp_rw [show ∀ f : Fin (n+m) → ℕ, ∑ j, f j = ∑ j, f (finSumFinEquiv j) from
      fun f ↦ (Equiv.sum_comp finSumFinEquiv f).symm]
    simp [extend,Fintype.sum_sum_type,Matrix.one_apply,apply_ite Int.natAbs,Finset.sum_add_distrib]
  have hy : size (extend p).y = size p.y := by
    unfold size
    rw [← Equiv.sum_comp finSumFinEquiv]
    simp [extend,Fintype.sum_sum_type]
  have hz : size (extend p).z = size p.z := by
    change mass (pack _ _ _ p.z) = _
    rw [Systematic.weight]
    simp [size]
  rw [hx,hy,hz]

def errorCost (a : Input q n m) (p : Proposal n m) :=
  size ((-(a.1 + value a.2.1 a.2.2 p.x p.y p.z)).map LatticeCrypto.centeredRepr)
    + size p.x + size p.y + size p.z

theorem passes (U : Sq q n) (a : Input q n m) (p : Proposal n m)
    (hn : 0 < n) (B : ℕ) (h : errorCost a p ≤ B) :
    Systematic.good (attach U a) (extend p) (n+B) := by
  refine ⟨Or.inl ?_,?_⟩
  · intro he
    let i : Fin n := ⟨0,hn⟩
    have := congrArg (fun M : Rect n (n+m) ↦ M i (finSumFinEquiv (.inl i))) he
    simp [extend] at this
  · unfold Systematic.cost Systematic.residual
    rw [signal]
    unfold errorCost at h
    have := amount p
    omega

variable [NeZero q] (F : Input q n m → Proposal n m)

def solves (B P : ℕ) :=
  Fintype.card (Input q n m) ≤ P * (Finset.univ.filter fun a ↦ errorCost a (F a) ≤ B).card

def compileTarget (K : Pair q n (n+m)) := extend (F (read K))

theorem transfer (hn : 0 < n) (B P : ℕ) (h : solves F B P) :
    many (compileTarget F) (n+B) P := by
  let S := Finset.univ.filter fun a ↦ errorCost a (F a) ≤ B
  let T := Finset.univ.filter fun K ↦ Systematic.good K (compileTarget F K) (n+B)
  have hb : ((Finset.univ : Finset (Sq q n)) ×ˢ S).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun z ↦ attach z.1 z.2)
    · rintro ⟨U,a⟩ ha
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
      simp only [compileTarget,read_attach]
      exact passes U a _ hn B (Finset.mem_filter.mp (Finset.mem_product.mp ha).2).2
    · rintro ⟨U,a⟩ _ ⟨V,b⟩ _ he
      apply Prod.ext
      · simpa [attach,head_join] using congrArg (fun K ↦ headBlock K.1) he
      · simpa only [read_attach] using congrArg read he
  rw [Finset.card_product,Finset.card_univ] at hb
  have he : Fintype.card (Pair q n (n+m)) =
      Fintype.card (Sq q n) * Fintype.card (Input q n m) := by
    simp only [Input,Pair,Fintype.card_prod]
    simp only [← Nat.card_eq_fintype_card,
      Matrix.card_matrix,Nat.card_fin,add_mul,pow_add]
    ring
  rw [many,he]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left P hb

def widen {d : ℕ} (e : n+m = d) : Pair q n d → Proposal n d := e ▸ compileTarget F

theorem wide {d : ℕ} (e : n+m = d) (hn : 0 < n) (B P : ℕ) (h : solves F B P) :
    many (widen F e) (n+B) P := by
  subst d
  exact transfer F hn B P h

open IntervalCover Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open WeakCompiler (candidate)

variable (M B P : Polynomial ℕ)
  (A : ∀ k, Input (aux (dimPoly+M) (dimPoly+B) k) (dimension k) (M.eval k) →
    Proposal (dimension k) (M.eval k))

noncomputable def proposalAt (k : ℕ) :=
  widen (A k) (d := (dimPoly+M).eval k) (by rw [Polynomial.eval_add,dim_eval])

theorem circular (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, solves (A k) (B.eval k) (P.eval k))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap
      (IntervalCover.plan (r := fun u ↦ trials 8 u * width u)
        (IntervalCover.solve (r := width) (compile (widthAt := width)
          (countAt := fun k ↦ width k * width k) (Pivot.proposal (buildMatrix
            (searchAt (dimPoly+(dimPoly+M)) (penalty P) (liftedAt (dimPoly+(dimPoly+M)) (dimPoly+B)
              (solverAt (dimPoly+M) (dimPoly+B) (proposalAt M B A)))
              (cap (dimPoly+(dimPoly+M)) (dimPoly+B)))))) 8))
        (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Divisor.approximate (dimPoly+M) (dimPoly+B) P (proposalAt M B A) D ?_ hz hc
  filter_upwards [hp] with k h
  rw [show (dimPoly+B).eval k = dimension k + B.eval k by rw [Polynomial.eval_add,dim_eval]]
  exact wide (A k) (by rw [Polynomial.eval_add,dim_eval]) (by rw [dim_eq]; unfold scale; positivity) _ _ h

end FormalProof4FHE.LWE.GSWOneCircular.Tensor.Frame.Target

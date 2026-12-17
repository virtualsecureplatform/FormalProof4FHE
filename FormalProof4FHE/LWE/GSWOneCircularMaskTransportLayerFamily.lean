import FormalProof4FHE.LWE.GSWOneCircularMaskTransportLayerCheck

/-! # A local sufficient condition for the original one-circular game -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique
  Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {n q d : ℕ} [NeZero q]

def applyStep (S : Finset (Fin d)) : Option (Fin d × Fin d) → Finset (Fin d)
  | none => S
  | some (i,j) => step i j S

def probes (B : Finset (Fin d)) :=
  Finset.univ.image fun t : Option (Fin d × Fin d) × Option (Fin d × Fin d) ↦
    applyStep (applyStep B t.1) t.2

theorem count_probes (B : Finset (Fin d)) : (probes B).card ≤ (d*d+1)^2 := by
  unfold probes
  refine Finset.card_image_le.trans ?_
  simp [sq]

theorem cover (B S : Finset (Fin d)) (h : S.card = B.card) (hd : (S \ B).card ≤ 2) :
    S ∈ probes B := by
  apply Finset.mem_image.mpr
  by_cases h0 : (S \ B).card = 0
  · exact ⟨(none,none),Finset.mem_univ _,(base_eq B S h h0).symm⟩
  by_cases h1 : (S \ B).card = 1
  · obtain ⟨u,v,T,_,_,_,_,ht,hm,he,_,_⟩ := back B S 0 h h1
    rw [base_eq B T ht hm] at he
    exact ⟨(none,some (u,v)),Finset.mem_univ _,he⟩
  obtain ⟨u,v,T,_,_,_,_,ht,hm,he,_,_⟩ := back B S 1 h (by omega)
  obtain ⟨i,j,U,_,_,_,_,hu,hz,hx,_,_⟩ := back B T 0 ht hm
  rw [base_eq B U hu hz] at hx
  rw [← hx] at he
  exact ⟨(some (i,j),some (u,v)),Finset.mem_univ _,he⟩

omit [NeZero q] in
theorem local_of_probes (F : Finset (Fin d) → ZMod q) (B : Finset (Fin d)) (L : ℕ)
    (h : ∀ S ∈ probes B, S.card = B.card → magnitude (F S) ≤ L) : Local F B L :=
  fun S hs hd ↦ h S (cover B S hs hd) hs

variable (g : GSWGadget.Parameters q) (p : ℕ) (e : Block.Pool.LayoutAt d n)
  (R rounds : ℕ) (D : Observer g n p)
  (C : Fin (d+1) → Outside g p d n → Update q d (errorCount g n p))

noncomputable def miss (L : ℕ) :=
  𝔼 z, 𝔼 a, failure g p e z (C (ticket a) z) (ticket a) L

theorem difference (L : ℕ) (h : ∀ w z, DegreeTwo (C w z)) :
    |Direct.curve g p (UniformInterval.sample q R rounds) D ∅ -
      Flood.selected g p R rounds D e C (fun _ ↦ ticket)| ≤
      Reduction.loss (errorCount g n p) R rounds (budget d L) + miss g p e C L := by
  rw [origin g p _ D e, Flood.selected, miss, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (a := Reduction.loss (errorCount g n p) R rounds (budget d L))
    (Finset.univ_nonempty (α := Outside g p d n))]
  rw [← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ ↦ ?_
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => lhs; rw [← Finset.expect_const (a := Reduction.loss (errorCount g n p) R rounds (budget d L))
    (Finset.univ_nonempty (α := Bits d))]
  rw [← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun a _ ↦ conditional g p e R rounds D z _ a L (h _ _)

noncomputable def dimPoly : Polynomial ℕ := 2 * (Polynomial.X + 1)^5

theorem dim_eval (k : ℕ) : dimPoly.eval k = dimension k := by
  simp [dimPoly, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]

theorem dimension_le (e : Block.Pool.LayoutAt d n) : d ≤ n := by
  have h := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_fin] at h
  omega

theorem circular {r : ℕ → ℕ} (D : ∀ k, ViewObserver k)
    (E : ∀ k, Block.Pool.LayoutAt (r k) (dimension k))
    (H : ∀ k, Fin (r k+1) → Outside (native k) (publicSamples k) (r k) (dimension k) →
      Update (modulus k) (r k) (count k))
    (hq : ∀ k w z, DegreeTwo (H k w z))
    (B : ℕ → ℕ) (Q : Polynomial ℕ)
    (hb : ∀ k, B k ≤ (Q.eval k + 1) * (narrowPrecision k + weight k))
    (hs : ∀ k w z, (H k w z).Small (narrowPrecision k) (B k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Flood.cost D E H k)))
    (hm : negligible (fun k ↦ ENNReal.ofReal
      (miss (native k) (publicSamples k) (E k) (H k) (weight k)))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  have hp (k : ℕ) : 16 * (r k + 1) ≤ (16 * (dimPoly + 1)).eval k := by
    simp [dim_eval]
    simpa using dimension_le (E k)
  apply (Flood.circular_iff D E H (fun _ _ ↦ ticket) _ hp hc B Q hb hs).mpr
  let P := 1 + dimPoly * (2 + dimPoly * 4)
  have hl (k : ℕ) : budget (r k) (weight k) ≤
      (P.eval k + 1) * (narrowPrecision k + weight k) := by
    have hd := dimension_le (E k)
    simp only [P, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_ofNat, dim_eval]
    unfold budget
    calc
      _ = (1 + r k * (2 + r k * 4)) * weight k := by ring
      _ ≤ _ := Nat.mul_le_mul (Nat.le_add_right_of_le (by gcongr)) (Nat.le_add_left _ _)
  refine negligible_of_le ?_ (negligible_ofReal_add
    (Flood.loss_negligible (fun k ↦ budget (r k) (weight k)) P hl) hm)
  intro k
  exact ENNReal.ofReal_le_ofReal (difference (native k) (publicSamples k) (E k)
    (wideRadius k) (retries k) (D k) (H k) (weight k) (hq k))

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Layer

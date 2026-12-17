import FormalProof4FHE.LWE.GSWOneCircularReorderEncoding

/-! # Randomized observers and deterministic nonuniform distinguishers -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate

variable {X : Type} {S : Signals X} {b : ℕ}

/-- Convex mixtures permit any input-independent coin distribution.
Every fixing of the coins must obey the same Boolean gate budget. -/
def Mixture (S : Signals X) (A : X → ProbComp Bool) (b : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (f : I → X → Bool),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, Builds S {f i} b) ∧
    ∀ x, Sketch.accept (A x) = ∑ i, p i * Sketch.accept (pure (f i x))

theorem of_coins {I : Type} [Fintype I] (coins : ProbComp I) (f : I → X → Bool)
    (h : ∀ i, Builds S {f i} b) :
    Mixture S (fun x ↦ coins >>= fun i ↦ pure (f i x)) b :=
  ⟨I, inferInstance, fun i ↦ Pr[= i | coins].toReal, f, fun _ ↦ ENNReal.toReal_nonneg,
    total coins, h, fun x ↦ expand coins (fun i ↦ pure (f i x))⟩

theorem and_eq (a b : Bool) :
    Sketch.accept (pure (a && b)) = Sketch.accept (pure a) * Sketch.accept (pure b) := by
  cases a <;> cases b <;> simp [Sketch.accept]

theorem fix [Fintype X] (A : X → ProbComp Bool) (ha : Mixture S A b) (R U : ProbComp X) :
    ∃ f : X → Bool, Builds S {f} b ∧
      |delta R U A| ≤ |delta R U (fun x ↦ pure (f x))| := by
  obtain ⟨I,inst,p,f,hp,ht,hf,he⟩ := ha
  have hn : (Finset.univ : Finset I).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at ht
    exact zero_ne_one ht
  let K := fun i x ↦ (pure (f i x) : ProbComp Bool)
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |delta R U (K j)|) hn
  refine ⟨f i,hf i,?_⟩
  have hs (P : ProbComp X) : score P A = ∑ j, p j * score P (K j) :=
    Sketch.linear P A p K he
  change |delta R U A| ≤ |delta R U (K i)|
  rw [delta,hs,hs,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => rw [← one_mul |delta R U (K i)|,← ht,Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp j)]
  exact mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ _)) (hp j)

open GSWSampling GSWStoredSecurityView
variable {q n d w : ℕ} (g : GSWGadget.Parameters q) (p : ℕ)
  (D : Observer g n p) (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n M

theorem compile (hq : q = 2^w) (z : Raw × Raw) (hd : Mixture (stored g p n w) D b) :
    Mixture (batch q d (M+M) w) (test g p D e z) (2*((n+1)*M*w*w+b)+1) := by
  obtain ⟨I,inst,c,f,hc,ht,hf,he⟩ := hd
  let L := prepare g p e (Fin.castAdd M) z.1
  let R := prepare g p e (Fin.natAdd M) z.2
  refine ⟨I × I,inferInstance, fun i ↦ c i.1 * c i.2,
    fun i x ↦ f i.1 (L x) && f i.2 (R x),fun _ ↦ mul_nonneg (hc _) (hc _),?_,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,ht,mul_one]
  · intro i
    rw [two_mul]
    exact combine (compose g p e hq (Fin.castAdd M) z.1 (hf i.1))
      (compose g p e hq (Fin.natAdd M) z.2 (hf i.2)) (· && ·)
  · intro x
    rw [calls]
    change Sketch.accept (both D D (L x) (R x)) = _
    rw [both_eq,he,he,Fintype.sum_prod_type,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [and_eq]
    ring

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit

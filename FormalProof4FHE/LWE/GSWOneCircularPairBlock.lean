import FormalProof4FHE.LWE.GSWOneCircularPairRefreshFamily
import FormalProof4FHE.LWE.GSWOneCircularCoreGame

/-! # Compiling only the products internal to a hidden secret block -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
open GSWSampling GSWSelfKey Prediction Reduction Restriction Tangent Recycle
open TFHE.NoiseBounds

variable {q d l n r : ℕ} [NeZero q] (u v : Fin d) (a T : ℕ) (S : Solver q d r)
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
local notation "N" => d.choose 2
local notation "H" => (d.choose 2 * (1+r))
local notation "M" => errorCount g n p
local notation "XType" => BatchTranscript (ZMod q) d (d.choose 2 * (1+r))

def terms (X : XType) (i : Triangle.Index d) := one u v a S i (slice N (1+r) X i)

def table (X : XType) : BatchTranscript (ZMod q) d N :=
  batch (fun i ↦ -(terms u v a S X i).1) (fun i ↦ (terms u v a S X i).2)

def compile : GSWTranscriptCompiler.Compiler (ZMod q) d H M :=
  fun X ↦ Core.compiler e a g p (table u v a S X)

def error (s : Bits d) (X : XType) : Vec q N :=
  fun i ↦ Product.value (binaryEmbed s) (terms u v a S X i) - Triangle.signal a s i

omit [NeZero q] in
theorem small (s : Bits d) (X : XType) (hx : allPass s u v a T S X)
    (i : Triangle.Index d) : (LatticeCrypto.centeredRepr (error u v a S s X i)).natAbs ≤ T := by
  obtain ⟨j,k,hjk,rfl⟩ := Triangle.covers i
  have hh := hx (Triangle.rank j k hjk)
  unfold success pass at hh
  rw [Half.pair_rank] at hh
  rw [error, Triangle.signal_rank, sub_neg_eq_add]
  exact hh

omit [NeZero q] in
theorem encode_eq (s : Bits d) (X : XType) :
    table u v a S X = encode (binaryEmbed s) (fun i ↦ -(terms u v a S X i).1)
      (error u v a S s X + Triangle.signal a s) := by
  refine Prod.ext rfl ?_
  funext i
  change (terms u v a S X i).2 =
    dotProduct (binaryEmbed s) (-(terms u v a S X i).1) +
      (error u v a S s X i + Triangle.signal a s i)
  rw [error, sub_add_cancel, dotProduct_neg, Product.value]
  abel

variable (χ : ProbComp (ZMod q)) (E : ℕ)

theorem on_success (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (s : Bits d) (X : XType) (hx : allPass s u v a T S X)
    (f : Vec q M) (hf : ∀ i, (LatticeCrypto.centeredRepr (f i)).natAbs ≤ E) :
    ¬bad (compile u v a S e g p) (internal e g p) (E + 2^a) (s,X,f) := by
  have hh := Core.compile_bound e s a g p (error u v a S s X)
    (fun i ↦ -(terms u v a S X i).1) T hb hs (small u v a T S s X hx)
  rw [← encode_eq] at hh
  rintro ⟨i,hi⟩
  apply hi.not_ge
  have hc : (LatticeCrypto.centeredRepr (residual (Core.compiler e a g p)
      (internal e g p) (s,table u v a S X,0) i)).natAbs ≤ 2^a :=
    Nat.le_of_not_lt fun ht ↦ hh ⟨i,ht⟩
  refine le_trans (le_of_eq ?_) ((centeredRepr_add_natAbs_le _ _).trans (Nat.add_le_add (hf i) hc))
  congr 2
  simp only [Reduction.residual, compile, Pi.sub_apply, Pi.add_apply, zero_add]
  abel

theorem conditional_rate (hq : 2 ∣ q) (hu : u ≠ v) (hb : g.base = 2)
    (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) (s : Bits d) :
    (rate χ u v a T S).toReal ^ N ≤ 1 -
      Pr[fun z ↦ bad (compile u v a S e g p) (internal e g p) (E + 2^a) (s,z) |
        aux χ H M s].toReal := by
  let P := fun z : XType × Vec q M ↦ allPass s u v a T S z.1
  have he : evalDist (Prod.fst <$> aux χ H M s) = evalDist (Twin.fixed χ H s) := by
    simp only [aux, Twin.fixed, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun A ↦ evalDist_bind_congr' _ fun f ↦ ?_
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  have hp : Pr[P | aux χ H M s] = rate χ u v a T S ^ N := by
    have hh := probEvent_congr' (p := allPass s u v a T S) (q := allPass s u v a T S)
      (fun _ _ ↦ Iff.rfl) he
    rw [probEvent_map, independent χ s u v a T S hq hu] at hh
    exact hh
  have ht := congrArg ENNReal.toReal (probEvent_compl (aux χ H M s) P)
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top, hp, ENNReal.toReal_pow,
    probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  refine le_sub_iff_add_le.mpr ((add_le_add le_rfl
    (ENNReal.toReal_mono probEvent_ne_top ?_)).trans_eq ht)
  apply probEvent_mono
  intro z hz hbad hpass
  exact on_success u v a T S e g p E hb hs s z.1 hpass z.2 (by
    intro i
    simp only [aux, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨A,_,f,_,y,hy,rfl⟩ := hz
    exact hχ _ (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ y hy i)) hbad

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block

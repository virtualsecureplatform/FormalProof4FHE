import FormalProof4FHE.LWE.GSWOneCircularPairIndependent

/-! # Power-law success without an observable success flag -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open Product GSWSelfKey Prediction Tangent Reduction GSWSampling

variable {q n r : ℕ} [NeZero q] (χ : ProbComp (ZMod q))
  (u v : Fin n) (a T : ℕ) (S : Solver q n r)
local notation "N" => n.choose 2
local notation "R" => (n.choose 2 * (1+r))

def build : Builder q n R := fun X i j ↦
  if h : i ≠ j then
    let b := Triangle.slot i j h
    one u v a S b (slice N (1+r) X b)
  else 0

omit [NeZero q] in
theorem correct (s : Bits n) (X : BatchTranscript (ZMod q) n R)
    (h : allPass s u v a T S X) (i j : Fin n) (hij : i ≠ j) :
    pass s a T i j (build u v a S X i j) := by
  have hp := h (Triangle.slot i j hij)
  simp only [build, dite_eq_left hij, success, Triangle.slot, Half.pair_rank] at hp ⊢
  rcases lt_or_gt_of_ne hij with h|h
  · simpa only [min_eq_left h.le, max_eq_right h.le] using hp
  · simpa only [min_eq_right h.le, max_eq_left h.le, pass,
      mul_right_comm _ (binaryEmbed s i) (binaryEmbed s j)] using hp

theorem tapes_law (m : ℕ) (hq : 2 ∣ q) (hu : u ≠ v) :
    Pr[fun t ↦ allPass t.1 u v a T S t.2.1 | tapes χ n R m] =
      rate χ u v a T S ^ N := by
  have he : evalDist ((fun t ↦ (t.1,t.2.1)) <$> tapes χ n R m) =
      evalDist (instanceDraw n R χ) := by
    simp only [tapes, aux, instanceDraw, map_eq_bind_pure_comp, Function.comp_def,
      bind_assoc, pure_bind]
    refine evalDist_bind_congr' _ fun s ↦ evalDist_bind_congr' _ fun A ↦
      evalDist_bind_congr' _ fun f ↦ ?_
    exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  let P := fun t : Bits n × BatchTranscript (ZMod q) n R ↦ allPass t.1 u v a T S t.2
  have hh := probEvent_congr' (p := P) (q := P) (fun _ _ ↦ Iff.rfl) he
  rw [probEvent_map] at hh
  refine hh.trans ?_
  have hc (s : Bits n) : Pr[P | (fun X ↦ (s,X)) <$> Twin.fixed χ R s] =
      rate χ u v a T S ^ N := by
    rw [probEvent_map]
    exact independent χ s u v a T S hq hu
  have hb := probEvent_bind_of_const ($ᵗ Bits n)
    (my := fun s ↦ (fun X ↦ (s,X)) <$> Twin.fixed χ R s) (p := P) (fun s _ ↦ hc s)
  simpa only [instanceDraw, Twin.fixed, map_eq_bind_pure_comp, Function.comp_def,
    bind_assoc, pure_bind, probFailure_eq_zero, tsub_zero, one_mul] using hb

theorem lower (g : GSWGadget.Parameters q) (p E : ℕ) (hq : 2 ∣ q) (hu : u ≠ v)
    (hb : g.base = 2) (hs : ∀ j : Fin g.levels, 2^(j.val-a)*T ≤ 2^a)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ E) :
    (rate χ u v a T S).toReal ^ N ≤ WeakCompiler.rate g p
      (compiler g p a (build u v a S)) χ (E + 2^a) := by
  let m := errorCount g n p
  let P := fun t : Tape q n R m ↦ allPass t.1 u v a T S t.2.1
  have he := probEvent_compl (tapes χ n R m) P
  have hp : Pr[P | tapes χ n R m] = rate χ u v a T S ^ N :=
    tapes_law χ u v a T S m hq hu
  have hh : Pr[miss g p a (build u v a S) T | tapes χ n R m] ≤
      Pr[fun t ↦ ¬ P t | tapes χ n R m] := by
    apply probEvent_mono''
    rintro t ⟨i,j,hij,hbad⟩ ht
    exact Nat.not_lt.mpr (correct u v a T S t.1 t.2.1 ht i j hij) hbad
  have hc := ENNReal.toReal_mono probEvent_ne_top
    ((failure_le g p a (build u v a S) T E hb hs χ hχ).trans hh)
  have ht := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top, hp, ENNReal.toReal_pow,
    probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  unfold WeakCompiler.rate
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hc).trans_eq ht)

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh

module
public import FormalProof4FHE.HasteBoots.WhirPooledRange
public import FormalProof4FHE.HasteBoots.WhirPooledJoint

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledFull
open InputIndexedOracle MeasureTheory
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirDynamicScript (Salt Bank dist issued)
open WhirDynamicGame (Registry Realization Game)
open WhirDynamicLocal (packet decoder)
open WhirPooledLedger (bill alert)
open WhirPooledAverage (mean unitCost unitRate)
open WhirPooledPost (seen next loss debit)
open WhirPooledAction (Focus)
open WhirPooledRange (slope margin)
open WhirPooledJoint (event)
open WhirDynamicFiber (iid)
open WhirDynamicSecurity (experiment realize shared)
open scoped Classical
noncomputable section

theorem minimum : unitRate ≤ slope := by
  unfold unitRate unitCost slope
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num

variable (t : Trusted) (c : Context) {n : ℕ}

theorem activated (z : Realization n) (i : Fin n) (s : Salt) (B : Bank)
    (G : ℕ) (hi : G ≤ 2^128) :
    WhirPooledPrefix.continuation t c z i s B (margin G) slope G := by
  intro j f d W plan le
  obtain ⟨md,mh⟩ := seen t c z i s B j f d W
  refine WhirPooledRegistration.activateWith t c j s plan _ _ minimum _ _ md mh ?_
  intro v
  let p := packet t c j v
  let a : Focus n := ⟨i,s,j,p.1,z,B,v⟩
  let V := decoder t c j p.1
  let g := f (issued s p)
  let d' := next i s j d p
  have live : d' a.i = a.entry := Function.update_self _ _ _
  exact WhirPooledRange.online G hi V.profile V.parse V.size (WhirPooledScan.scan t c a g d' W)
    (fun w => debit t c z i s B j f d W (v,w)) (fun w => loss t c z i s B j f d W (v,w))
    (fun w => WhirPooledScan.simulation t c a w d' g W live)
    (md.comp measurable_prodMk_left)
    (fun w => (WhirPooledLedger.cap t c (a.world w) i g d' W).trans le)


def extra (W : ℕ) := margin W + (W : ENNReal) / 2^256

/-- All 64-bit slot names together fit in the remaining rate,
including pre-registration salt predictions. -/
theorem fits (W : ℕ) (fit : n ≤ 2^64) :
    (n : ENNReal) * extra W + W * slope ≤ (W : ENNReal) / 2^128 := by
  have le : (n : ENNReal) ≤ 2^64 := by exact_mod_cast fit
  refine (add_le_add (mul_le_mul_of_nonneg_right le bot_le) le_rfl).trans ?_
  unfold extra margin slope
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_div,ENNReal.toReal_pow,
    ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofNat]
  norm_num
  linarith only [Nat.cast_nonneg (α := ℝ) W]

variable (g : Game n)
theorem joint (fit : n ≤ 2^64) (W : ℕ) (hi : W ≤ 2^128) :
    iid dist n (event t c g W) ≤ (W : ENNReal) / 2^128 := by
  let d : Registry n := fun _ => none
  let D := fun i z => bill t c z g d W i
  have md (i) : Measurable (D i) := WhirPooledVisible.measurable t c i g d W
  have each (i) : iid dist n {z | alert t c z i g d W} ≤
      extra W + mean (iid dist n) (D i) * slope := by
    refine WhirPooledFiber.affine dist i _ _ (WhirPooledVisible.visible t c i g d W).2
      (md i) _ _ ?_
    intro z
    unfold extra
    rw [add_right_comm]
    exact WhirPooledSlot.estimate t c z i _ _ g d W fun s B =>
      WhirPooledPrefix.prefixWith t c z i s B _ _ W (activated t c z i s B W hi)
        g d W W rfl le_rfl le_rfl
  rw [show event t c g W = ⋃ i, {z | alert t c z i g d W} by ext; simp [event,d]]
  refine (measure_iUnion_fintype_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => each i)).trans ?_)
  rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.sum_mul]
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ bot_le)) (fits W fit)
  unfold mean
  rw [← lintegral_finsetSum (f := fun i z => (D i z : ENNReal)) Finset.univ (fun i _ => (measurable_of_countable (fun k : ℕ => (k : ENNReal))).comp (md i))]
  refine (lintegral_mono (g := fun _ => (W : ENNReal)) ?_).trans (by simp)
  intro z
  change (∑ i, (D i z : ENNReal)) ≤ (W : ENNReal)
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (WhirPooledLedger.conserved t c z g d W)

variable {k : ℕ} (code : Fin n ↪ (Fin k → Byte)) (salt : Salt ↪ (Fin 32 → Byte))

theorem pooled (fit : n ≤ 2^64) (W : ℕ) (hi : W ≤ 2^128) :
    experiment n (realize code salt ⁻¹' event t c g W) ≤ (W : ENNReal) / 2^128 :=
  ((shared code salt).measure_preimage_le _).trans (joint t c g fit W hi)

end
end FormalProof4FHE.HasteBoots.WhirPooledFull

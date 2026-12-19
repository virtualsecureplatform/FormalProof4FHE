module
public import FormalProof4FHE.TFHE.PBSFiberExtract
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Fiber
open Double Triple.Dormant

def generated (p : Trial) (i : RoundIdx) (W : Block) :=
  ((p.t.library stock).numerical p.s (stock_accuracy p.t) stock_caps).generated i
    (blockAt p.s p.x i W)

structure Common (p q : Trial) : Prop where
  table : p.t = q.t
  key : p.addr.key = q.addr.key
  blocks : ∀ i W, generated p i W = generated q i W

theorem common_ref (s : Setup stock) (t : Twiddles) (r : RowWords)
    (u v : Vector) (i j : Fin 2048) :
    Common (refTrial s t r u i) (refTrial s t r v j) :=
  ⟨rfl,rfl,fun _ _ => rfl⟩

theorem live_step (p : Trial) (i : RoundIdx) (x : Stored) (h : Live p.addr i x)
    (W : Block) (b : Bool) (j : Index) :
    p.step i x W b j ≡ x b j + (p.t.library stock).fused (digits p.addr i x)
      (column (selector (p.addr.key i)) (generated p i W) b) j [ZMOD 2^32] := by
  have hs : ¬ skip p.addr i = true := by
    intro he
    obtain ⟨z,k,hn⟩ := h
    apply hn
    simp only [digits,decompose,difference_skip p.addr i x he,Pi.zero_apply,
      signedDigit_zero _ _ (by decide : stock.levels * stock.bgBits ≤ 32)]
  let n := (p.t.library stock).numerical p.s (stock_accuracy p.t) stock_caps
  change cmuxStep n.backend p.addr i x (blockAt p.s p.x i W) b j ≡ _ [ZMOD 2^32]
  rw [n.step,show n.cmux = (p.t.library stock).error from rfl,
    Library.step_eq (hp := by decide),Library.step,ite_eq_right hs]
  exact Int.emod_emod _ _

/-- Both finite executions add the very same computed integer. The
rounding error cancels, including when one path skips a zero step. -/
theorem exact_difference (p q : Trial) (hc : Common p q) (i : RoundIdx)
    (x y : Stored) (h : equalDigits p q i x y) (W : Block) (b : Bool) (j : Index) :
    p.step i x W b j - q.step i y W b j ≡ x b j - y b j [ZMOD 2^32] := by
  have he : digits p.addr i x = digits q.addr i y := funext h
  have hl : Live p.addr i x ↔ Live q.addr i y := by unfold Live;rw [he]
  by_cases hx : Live p.addr i x
  · have ht := (live_step p i x hx W b j).sub (live_step q i y (hl.mp hx) W b j)
    rw [hc.table,hc.key,hc.blocks,he,add_sub_add_right_eq_sub] at ht
    exact ht
  have hy : ¬ Live q.addr i y := mt hl.mpr hx
  rw [Trial.step,Trial.step,advance_idle _ _ _ _ _ _ _ hx,advance_idle _ _ _ _ _ _ _ hy]
  exact Int.ModEq.sub (Int.emod_emod _ _) (Int.emod_emod _ _)

theorem exact_close (reuse : Bool) {d x y : ℤ} (h : closeTo d (factor reuse*y))
    (he : y ≡ x [ZMOD 2^32]) : closeTo d (factor reuse*x) := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q,hq.of_eq ((he.symm.mul_left _).sub_right _) le_rfl⟩

end Circuit.Fiber
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

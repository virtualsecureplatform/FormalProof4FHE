module
public import FormalProof4FHE.HasteBoots.HayateFold
public import FormalProof4FHE.HasteBoots.HayateRetry

@[expose] public section
/-!
# One WHIR round against a quantum oracle algorithm

Every cell contains a uniform string of 8f bytes. Both the scalar fold
challenges and the final ordered coset draws use this response type.
Their domains are disjoint. The fold tests can depend on the submitted
proof and earlier challenges through the current input. The target is
allowed to depend on every folding challenge. The final query input must
bind the agreeing positions. A decoder mismatch is kept separate.
-/
namespace FormalProof4FHE.HasteBoots.HayateQuantumFold

open HayateFold HayateReplay HayateFiatShamir HayateTape
open WhirAgreement WhirCosetEvaluation WhirNoPowQueries
open WhirCosetFold (Block)
open WhirFoldTransfer (vertices sample close)
open NativeFields
open HayateGoldSix (K)
open Quantum OracleSpec OracleComp MeasureTheory
open scoped Classical ENNReal
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024

variable {f t b k d n : ℕ} {agr : ℚ} {X S : Type}

/-- A shorter answer uses the first bytes, in order. -/
def firstBytes (h : t ≤ f) (raw : RawNoPow f) : RawNoPow t :=
  fun i => raw (Fin.castLE (Nat.mul_le_mul_right 8 h) i)

theorem prefix_law (h : t ≤ f) (event : RawNoPow t → Prop) :
    fraction (fun v : RawNoPow f => event (firstBytes h v)) = fraction event := by
  let e := (Equiv.arrowCongr
    ((finCongr (show f*8 = t*8 + (f-t)*8 by omega)).trans finSumFinEquiv.symm)
    (Equiv.refl InputIndexedOracle.Byte)).trans
      (Equiv.sumArrowEquivProdArrow (Fin (t*8)) (Fin ((f-t)*8)) InputIndexedOracle.Byte)
  have same (v : RawNoPow f) : firstBytes h v = (e v).1 := by
    funext i
    apply congrArg v
    rfl
  have pr := SampleableType.prEvent_uniformSample_equiv e (fun w => event w.1)
  have law := pr.trans (SampleableType.prEvent_uniformSample_fst event)
  simp_rw [same]
  exact (real_uniform _).symm.trans ((congrArg ENNReal.toReal law).trans (real_uniform _))

/-- Remaining Boolean vertices recorded at a scalar challenge. -/
abbrev Frame (n : ℕ) := Σ j : ℕ, Cube (j+1) → Fin n → K

def layer {I : Type} (C : I → Submodule K (Fin n → K)) (u : Frame n) :=
  layerBad C (base u.2) (delta u.2)

def sequence : (j : ℕ) → (Cube j → Fin n → K) → (Fin j → K) → (Fin j → Frame n) → Prop
  | 0, _, _, _ => True
  | j+1, v, α, frames => frames 0 = ⟨j,v⟩ ∧
      sequence j (reduce v (α 0)) (Fin.tail α) (Fin.tail frames)

theorem clean {I : Type} (C : I → Submodule K (Fin n → K)) (j : ℕ)
    (v : Cube j → Fin n → K) (α : Fin j → K) (frames : Fin j → Frame n)
    (ok : sequence j v α frames) (avoid : ∀ i, ¬ layer C (frames i) (α i)) :
    α ∉ tensorBad C j v := by
  induction j with
  | zero =>
    intro hit
    obtain ⟨i,hi,l,miss⟩ := (Finset.mem_filter.mp hit).2
    have eq : l = Fin.elim0 := by funext a; exact Fin.elim0 a
    rw [eq] at miss
    exact miss hi
  | succ j ih =>
    intro hit
    rw [sequence] at ok
    have now := avoid 0
    rw [ok.1] at now
    exact ih _ _ _ ok.2 (fun i => avoid i.succ) (descend C v α hit now)

variable (p : Params b k d agr) (w : K)

def one (u : Frame (2^b)) (raw : RawNoPow f) :=
  (HayateTape.sextic raw).elim True (layer (p.relation w) u)

def scalarCost (bits : ℕ) := 1 / (2:ℝ)^320 + (cost bits : ℝ) / Fintype.card K

theorem two : (2:K) ≠ 0 := by
  have h := (CharP.cast_eq_zero_iff K goldilocksModulus 2).not.mpr
    (by decide : ¬ goldilocksModulus ∣ 2)
  simpa using h

theorem scalar_rate (half : w^(2^(b+k-1)) = -1) (room : 17 ≤ f)
    (u : Frame (2^b)) : rate (one (f := f) p w) u ≤ scalarCost (b+k) := by
  have c := layer_bound (p.line HayateFold.sextic two half) (base u.2) (delta u.2)
  refine (risk room (layer (p.relation w) u)).trans (add_le_add le_rfl ?_)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (c.trans (Nat.sub_le _ _))) (by positivity)

def scalar (raw : RawNoPow f) := (HayateTape.sextic raw).getD 0

theorem one_avoided (u : Frame (2^b)) (raw : RawNoPow f) (h : ¬ one p w u raw) :
    ¬ layer (p.relation w) u (scalar raw) := by
  unfold one at h
  unfold scalar
  cases he : HayateTape.sextic raw <;> simp_all

structure Decoder (X : Type) (b k : ℕ) where
  frame : Fin k → X → Frame (2^b)
  positions : X → Finset (Fin (2^b))

variable (dec : Decoder X b k) (h : t ≤ f)

def test : Fin (k+1) → X → RawNoPow f → Prop :=
  Fin.lastCases (fun x raw => HayateQuery.bad agr (dec.positions x) (firstBytes h raw))
    (fun i x raw => one p w (dec.frame i x) raw)

def allowance (k bits t : ℕ) (agr : ℚ) : Fin (k+1) → ℝ :=
  Fin.lastCases ((agr^t : ℚ) : ℝ) (fun _ => scalarCost bits)

theorem local_rate (half : w^(2^(b+k-1)) = -1) (room : 17 ≤ f) (ha : 0 ≤ agr)
    (i : Fin (k+1)) (x : X) :
    rate (test p w dec h i) x ≤ allowance k (b+k) t agr i := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [test, allowance, Fin.lastCases_last]
    exact (prefix_law h (HayateQuery.bad agr (dec.positions x))).le.trans
      (HayateQuery.rate_le ha (show b ≤ 64 from (Nat.le_add_right b k).trans p.fits) _)
  · simp only [test, allowance, Fin.lastCases_castSucc]
    exact scalar_rate p w half room (dec.frame j x)

/-- The decoder need only be correct at the inputs actually replayed.
    It must bind the sample set before the final query response. -/
def linked (x : Fin (k+1) → X) (v : Fin (2^b) → Block K k) (α : Fin k → K)
    (target : ℕ → K) (d : ℕ) :=
  sequence k (vertices (inverses w k) v) α (fun i => dec.frame i (x i.castSucc)) ∧
  dec.positions (x (Fin.last k)) = sample w d v α target

def loss (x : Fin (k+1) → X) (r : Fin (k+1) → RawNoPow f) :=
  let α := fun i : Fin k => scalar (r i.castSucc)
  (∃ i : Fin k, HayateTape.sextic (r i.castSucc) = none) ∨
  ∃ v target, linked w dec x v α target d ∧
    ¬ close w d p.minHits v α target ∧
    HayateQuery.hits (sample w d v α target) (firstBytes h (r (Fin.last k)))

theorem detected (half : w^(2^(b+k-1)) = -1)
    (x : Fin (k+1) → X) (r : Fin (k+1) → RawNoPow f)
    (hit : loss p w dec h x r) : ∃ i, test p w dec h i (x i) (r i) := by
  by_contra! avoid
  let α := fun i : Fin k => scalar (r i.castSucc)
  have ok (i : Fin k) : ¬ one p w (dec.frame i (x i.castSucc)) (r i.castSucc) := by
    simpa only [test, Fin.lastCases_castSucc] using avoid i.castSucc
  rcases hit with ⟨i, miss⟩ | ⟨v, target, ⟨frames, pos⟩, far, hits⟩
  · exact ok i (by simp [one, miss])
  · have safe := clean (p.relation w) _ _ α _ frames
      (fun i => one_avoided p w _ _ (ok i))
    have bound := p.far two half v α safe target far
    apply avoid (Fin.last k)
    rw [test, Fin.lastCases_last, pos]
    exact ⟨bound,hits⟩

def budget (bits k t : ℕ) (agr : ℚ) : ℝ :=
  (k : ℝ) * scalarCost bits + ((agr^t : ℚ) : ℝ)

theorem sum (bits k t : ℕ) (agr : ℚ) :
    ∑ i, allowance k bits t agr i = budget bits k t agr := by
  simp only [Fin.sum_univ_castSucc, allowance, Fin.lastCases_castSucc, Fin.lastCases_last,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, budget]

theorem cheap (width : n ≤ 21) : scalarCost n ≤ 1 / (2:ℝ)^308 := by
  have h := cost_le width
  have m := HayateGoldSix.size.1
  unfold scalarCost
  have up : (cost n : ℝ) / Fintype.card K ≤ ((2:ℝ)^74) / (2:ℝ)^383 := by
    gcongr
    · exact_mod_cast h
    · exact_mod_cast m.le
  refine le_trans (add_le_add le_rfl up) ?_
  norm_num

theorem small (width : n ≤ 21) (folds : k ≤ 4)
    (cap : agr^t ≤ (1:ℚ) / ((2^268 : ℕ) : ℚ)) :
    budget n k t agr ≤ 1 / (2:ℝ)^267 := by
  have hc := (Rat.cast_le (K := ℝ)).mpr cap
  unfold budget
  have hs : 0 ≤ scalarCost n := by unfold scalarCost; positivity
  refine le_trans (add_le_add (mul_le_mul (Nat.cast_le.mpr folds) (cheap width)
    hs (by positivity)) hc) ?_
  norm_num

variable {D : Type} [Fintype D] [DecidableEq D]
    {L : LocalSig} {W : QReg → Type} {A : QReg}
    (m : Machine X (RawNoPow f) S (k+1))
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D (RawNoPow f)) W A) (ρ : SubState A)
    (tag : Fin (k+1) × X → D) (init : (D → RawNoPow f) → (Σ B, W B) → S)

def failed (oracle : D → RawNoPow f) (leaf : Σ B, W B) :=
  let x := fun i : Fin (k+1) => m.input i (m.run (oracle ∘ tag) (init oracle leaf) i.val)
  loss p w dec h x (fun i => oracle (tag (i,x i)))

theorem quantum (half : w^(2^(b+k-1)) = -1) (room : 17 ≤ f)
    (ha : 0 ≤ agr) (cap : agr^t < 1)
    (inj : Function.Injective tag)
    (stable : ∀ g j, (∀ z, z ∉ Set.range tag → g z = j z) → init g = init j)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q) :
    success I adv ρ (failed p w dec h m tag init) ≤
      ENNReal.ofReal (budget (b+k) k t agr) *
      ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q))^2) := by
  rw [← sum]
  refine m.hitsIn I ρ adv tag inj hq hQ init stable (test p w dec h) _ ?_ ?_
    (local_rate p w dec h half room ha) _ ?_
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [allowance, Fin.lastCases_last]; positivity
    · rw [allowance, Fin.lastCases_castSucc, scalarCost]; positivity
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [allowance, Fin.lastCases_last]
      exact_mod_cast cap
    · rw [allowance, Fin.lastCases_castSucc]
      exact (cheap p.width).trans_lt (by norm_num)
  · intro g leaf hit
    exact detected p w dec h half _ _ hit

end
end FormalProof4FHE.HasteBoots.HayateQuantumFold

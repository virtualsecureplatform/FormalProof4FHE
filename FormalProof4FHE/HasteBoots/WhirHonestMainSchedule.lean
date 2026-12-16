module
public import FormalProof4FHE.HasteBoots.WhirProbeSchedule
public import FormalProof4FHE.HasteBoots.WhirHonestMainTrial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirHonestMainSchedule
open WhirGroundQueries (answer)
open WhirHonestNonceScope (Separated)
open WhirHonestAdaptivePrefix (Framed)
open WhirProbeSchedule (price)
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirMainInner (Readers schedule)
open WhirStageReader (Spec)
open WhirJointQueries (Log queryInput budget)
open WhirMultiProof (Cache)
open WhirMerkleCache (cache)
open WhirFoldTransfer (Attempt covered valid sample query_budget)
open WhirProbeCache (cost Local)
open WhirGoldFour (K)
open WhirMainProbe (first second third last first_local second_local third_local last_local)
noncomputable section

variable {X : Type} (pre : OracleProgram.Program X) {S R : Type} {q g p r : ℕ} (step : S → OracleMachine.Command S R)
    (start : S) (ctx pr : Digest) (grind : g = 17 ∨ g = 18) (base : Readers S R q) (spec : Spec p r)

def Sound {b k : ℕ} (pick : Cache → Fin (q+1) → Log (S ⊕ R) → Attempt b k)
    (w : K) (d t g A : ℕ) (u : World) :=
  ∀ a : Attempt b k, Framed u a.seed → 728 < (queryInput a.seed a.nonce t).length →
    covered step start q (pick (cache step start q u)) t a u →
    valid w d t g a u → A ≤ (sample w d a.word a.alpha a.target).card * 2^k

theorem charge (sep : Separated pre) {b k n : ℕ} {root : Fin n → Log (S ⊕ R) → Digest} {depth : Fin n → ℕ}
    {pick : X → Cache → Fin (q+1) → Log (S ⊕ R) → Attempt b k}
    (small : ∀ j, depth j ≤ 15) (locality : ∀ x, Local q root depth (pick x))
    (fits : b ≤ 64) (w : K) (d t g A : ℕ) {bound : ℚ}
    (price : budget (2^(24-g)) t b ((A-1)/2^k) ≤ bound) :
    ∃ e : Set World, law e ≤ (n : ENNReal) * cost q +
        ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal (bound : ℝ) ∧
      ∀ u ∉ e, Sound step start (pick (answer pre u)) w d t g A u := by
  obtain ⟨e,sz,ok⟩ := WhirHonestMainTrial.uniform pre step start q pick t root depth sep small locality fits w d g A
  exact ⟨e,sz.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (WhirRomSecurity.ofReal_rat_le_of_le price) bot_le)),ok⟩

def Checks (u : World) :=
  let c := schedule pr grind base
  Sound step start (first step ctx pr grind base spec) c.first.w 17 106 g c.first.cert.A u ∧
  Sound step start (second step ctx pr grind base spec) c.second.w 13 106 g c.second.cert.A u ∧
  Sound step start (third step ctx pr grind base spec) c.third.w 9 59 g c.third.cert.A u ∧
  Sound step start (last step ctx pr grind base spec) c.last.w 6 39 g c.last.cert.A u

open WhirVeilOffsets (tailEnd)
open WhirMainConfigured (loc0 loc1 loc2 loc3)
open WhirMainProbe (firstKey keys lastKey)
open WhirRootReader (digest)

variable {width : X → ℕ} (family : ∀ x, Spec (width x) r)
    (same : ∀ x, tailEnd pr (family x) = tailEnd pr spec)

include same in
private theorem offsets (x : X) : loc0 pr (family x) = loc0 pr spec := by
  unfold loc0 WhirMainLocator.initial
  rw [same x]

include same in
private theorem first_family (x : X) :
    Local q (fun (_ : Fin 1) h => digest (firstKey step pr spec h))
      (fun _ => 15) (first step ctx pr grind base (family x)) := by
  simpa only [firstKey,offsets pr spec family same x] using
    first_local step ctx pr grind base (family x)

include same in
private theorem second_family (x : X) :
    Local q (keys step (schedule pr grind base).second (loc1 pr spec) (loc0 pr spec) 0 1)
      (fun j => if j = 0 then 15 else 13) (second step ctx pr grind base (family x)) := by
  simpa only [loc1,offsets pr spec family same x] using
    second_local step ctx pr grind base (family x)

include same in
private theorem third_family (x : X) :
    Local q (keys step (WhirMainChecks.third pr grind base) (loc2 pr spec) (loc1 pr spec) 1 4)
      (fun j => if j = 0 then 13 else 12) (third step ctx pr grind base (family x)) := by
  simpa only [loc2,loc1,offsets pr spec family same x] using
    third_local step ctx pr grind base (family x)

include same in
private theorem last_family (x : X) :
    Local q (fun (_ : Fin 1) h =>
      digest (lastKey step (loc3 pr spec) (loc2 pr spec) (schedule pr grind base).last h))
      (fun _ => 12) (last step ctx pr grind base (family x)) := by
  simpa only [loc3,loc2,loc1,offsets pr spec family same x] using
    last_local step ctx pr grind base (family x)

include same in
theorem all (sep : Separated pre) :
    ∃ exc : Set World, law exc ≤ price q ∧
      ∀ u ∉ exc, Checks step start ctx pr grind base (family (answer pre u)) u := by
  let c := schedule pr grind base
  obtain ⟨e,se,he⟩ := charge pre step start sep (fun _ => by decide)
    (first_family step ctx pr grind base spec family same) (by decide) c.first.w 17 106 g _ c.first.price
  obtain ⟨f,sf,hf⟩ := charge pre step start sep (by intro j; split <;> decide)
    (second_family step ctx pr grind base spec family same) (by decide) c.second.w 13 106 g _ c.second.price
  obtain ⟨a,sa,ha⟩ := charge pre step start sep (by intro j; split <;> decide)
    (third_family step ctx pr grind base spec family same) (by decide) c.third.w 9 59 g _
    (query_budget (b := 13) (k := 4) (d := 9) c.third.cert grind c.third.params.2.2.1)
  obtain ⟨b,sb,hb⟩ := charge pre step start sep (fun _ => by decide)
    (last_family step ctx pr grind base spec family same) (by decide) c.last.w 6 39 g _
    (query_budget (b := 12) (k := 3) (d := 6) c.last.cert grind c.last.params.2.2.1)
  refine ⟨(e ∪ f) ∪ (a ∪ b),(measure_union_le _ _).trans
    ((add_le_add ((measure_union_le _ _).trans (add_le_add se sf))
      ((measure_union_le _ _).trans (add_le_add sa sb))).trans ?_),?_⟩
  · have early : ENNReal.ofReal ((3 / 2^132 : ℚ) : ℝ) = 3 / 2^132 := by
      push_cast
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
    have term : ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) = 1 / 2^130 := by
      push_cast
      rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
        ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]
    have four : 2 * (3 / 2^132 : ENNReal) + 2 * (1 / 2^130) = 7 / 2^131 := by
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]
    unfold price
    rw [early,term,← four]
    simp only [Nat.cast_one,Nat.cast_ofNat]
    exact le_of_eq (by ring)
  intro u out
  simp only [Set.mem_union,not_or] at out
  exact ⟨he u out.1.1,hf u out.1.2,ha u out.2.1,hb u out.2.2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestMainSchedule

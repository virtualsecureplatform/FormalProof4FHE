module
public import FormalProof4FHE.TFHE.PBSFeedbackStep
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.Triple
open MeasureTheory ProbabilityTheory Words Words.Native Words.Fourier Words.Fourier.Stockham Projected
noncomputable section
set_option synthInstance.maxSize 4096

namespace Feedback
variable (rows : RowLaws stock) (t : Twiddles) (initial : Bool)
  (C : Sample → Cipher) (ls : List Shared.Link)

def seed (e : Extra) (b : Base) (y : RightMask) (v : Draw) : Cipher :=
  C ((order false).symm ((b,y,v.1),e.1),v.2.1,v.2.2,e.2)

def start (w : Sample) := seed C ((order false w.1).2,w.2.2.2)
  (gate false w).1 (gate false w).2.1

theorem start_eq (w : Sample) : start C w (gate false w).2.2 = C w := by
  simp [start,seed,gate]

theorem same_key (w : Sample) (a : Bool) (r : Shared.Fresh) (ct : Cipher) :
    Shared.advance t .nand a (baseSetup (gate false w).1) (gate false w).2.2 r ct =
      evaluate t .nand (sampledKey t (gate false w))
        (encrypt (baseSetup (gate false w).1) (rightMask (r.2.1,r.1)) a r.2.2.1) ct := rfl

def risk (w : Path ls.length) :=
  Shared.broken t (baseSetup (gate false w.2).1) initial (start C w.2)
    ls w.1 (gate false w.2).2.2

theorem transfer (n : ℕ)
    (E : Setup stock → (Draw → Cipher) → Shared.History n → Draw → Prop)
    (q : ℝ) (hq : 0 ≤ q)
    (bound : ∀ s D, FitsKey joint s →
      (Shared.pathLaw rows n).real {w | E s D w.1 w.2} ≤ q) :
    (draws rows n).real {w | E (baseSetup (gate false w.2).1)
      (start C w.2) w.1 (gate false w.2).2.2} ≤ 1/2^44 + q := by
  let P (u : Extra × Shared.StockPath n) :=
    E (baseSetup u.2.1) (seed C u.1 u.2.1 u.2.2.1)
      u.2.2.2.1 u.2.2.2.2
  have hp : ((extraLaw rows).prod (Shared.stockLaw rows n)).real (Set.ofPred P) ≤
      1/2^44 + q := by
    apply Gates.average _ _ (by positivity)
    intro e
    have hk : (Shared.stockLaw rows n).real
        {v | ¬ FitsKey joint (baseSetup v.1)} ≤ 1/2^44 := by
      have hf : HasLaw Prod.fst (uniform Base) (Shared.stockLaw rows n) :=
        measurePreserving_fst.hasLaw
      rw [hf.measureReal_eq (p := fun u => ¬ FitsKey joint (baseSetup u))
        ((Set.to_countable _).measurableSet)]
      have he (z : Setup stock) : FitsKey joint z ↔ FitsKey tight z :=
        ⟨fun h => ⟨h.low,h.high⟩, fun h => ⟨h.low,h.high⟩⟩
      simp only [he]
      exact Exact.key_tail
    have hb : (Shared.stockLaw rows n).real
        {v | FitsKey joint (baseSetup v.1) ∧ P (e,v)} ≤ q := by
      have hn := hq
      apply Gates.average _ _ hn
      intro b
      by_cases h : FitsKey joint (baseSetup b)
      · simp only [h,true_and]
        apply Gates.average _ _ hn
        intro y
        exact bound (baseSetup b) (seed C e b y) h
      simpa only [h,false_and,Set.ofPred_false,measureReal_empty] using hn
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add hk hb))
    exact fun v bad => or_iff_not_imp_left.mpr fun hn => ⟨not_not.mp hn,bad⟩
  rw [← (reordered rows n).measureReal_eq (p := P)
    ((Set.to_countable _).measurableSet)] at hp
  exact hp

theorem risk_bound :
    (draws rows ls.length).real (Set.ofPred (risk t initial C ls)) ≤
      1/2^44 + ls.length * Shared.rate := by
  exact transfer rows C ls.length (fun s D => Shared.broken t s initial D ls)
    _ (by unfold Shared.rate; positivity)
    (fun s D hk => Shared.broken_bound t s rows initial D hk ls)

/-- Local renewal at any fixed depth, allowing arbitrary earlier failures. -/
theorem edge41 (l : Shared.Link) :
    (draws rows (l::ls).length).real {w | Shared.edge t (baseSetup (gate false w.2).1)
      initial (start C w.2) l ls w.1 (gate false w.2).2.2} ≤ 1/2^41 := by
  exact (transfer rows C (l::ls).length (fun s D => Shared.edge t s initial D l ls)
    Shared.rate (by norm_num [Shared.rate])
    (fun s D hk => Shared.edge_bound t s rows initial D hk l ls)).trans (by norm_num [Shared.rate])

instance drawsProb (n : ℕ) : IsProbabilityMeasure (draws rows n) := by
  unfold draws Shared.history
  infer_instance

variable (reuse i j k l : Bool)

/-- Count only gates that are actually used. -/
def gates (repeatChild : Bool) : ℕ := if repeatChild then 2 else 3

theorem seed_bound :
    (law rows).real (Set.ofPred (anyFail t reuse i j k l)) ≤
      ((gates reuse : ℝ) + 1)/2^41 := by
  cases reuse
  · exact (circuit39 t false i j k l rows).trans (by norm_num [gates])
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add (child41 rows t false i j) (parent40 t true i j k l rows)).trans
      (by norm_num [gates])))
  intro w hw
  apply or_iff_not_imp_left.mpr
  intro h
  have hy := child_good t i j w false h
  change parentFail t true i j k l w
  unfold parentFail
  rw [wires_eq]
  exact ⟨hy,hy,(hw.resolve_left h).resolve_left (fun he => (by decide : true ≠ false) he.1)⟩

def failure (w : Path ls.length) :=
  anyFail t reuse i j k l w.2 ∨
    Shared.anyBad t (baseSetup (gate false w.2).1) (target reuse i j k l)
      (start (result3 t reuse i j k l) w.2) ls w.1 (gate false w.2).2.2

theorem depth :
    (draws rows ls.length).real (Set.ofPred (failure t ls reuse i j k l)) ≤
      ((gates reuse : ℝ) + 1)/2^41 + (1/2^44 + ls.length * Shared.rate) := by
  have hf : HasLaw Prod.snd (law rows) (draws rows ls.length) :=
    measurePreserving_snd.hasLaw
  have hs := seed_bound rows t reuse i j k l
  rw [← hf.measureReal_eq (p := anyFail t reuse i j k l)
    ((Set.to_countable _).measurableSet)] at hs
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    (add_le_add hs (risk_bound rows t (target reuse i j k l) (result3 t reuse i j k l) ls)))
  rintro ⟨h,w⟩ (bad|bad)
  · exact Or.inl bad
  rcases Shared.cover t (baseSetup (gate false w).1) (target reuse i j k l)
      (start (result3 t reuse i j k l) w) ls h (gate false w).2.2 bad with hb|hb
  · refine Or.inl (Or.inr (Or.inr ?_))
    rw [start_eq,outsideAt_iff _ _ (by decide : 8 < Wide.lim.d)] at hb
    intro good
    apply hb
    have hc (c : Cipher) : (readPhase (baseSetup (gate false w).1) c).val ≡
        Native.phase (setup w.1.1) c [ZMOD 2^32] := by
      change ((BitVec.ofInt 32 (Native.phase (baseSetup (gate false w).1) c)).toNat:ℤ) ≡ _ [ZMOD 2^32]
      rw [Native.unsigned,Int.ModEq,Int.emod_emod]
      rfl
    exact (Native.close_congr (hc _)).mpr good
  exact Or.inr hb

theorem depth40 :
    (draws rows ls.length).real (Set.ofPred (failure t ls reuse i j k l)) ≤
      ((gates reuse : ℝ) + ls.length)/2^40 := by
  refine (depth rows t ls reuse i j k l).trans ?_
  unfold Shared.rate
  cases reuse <;> norm_num [gates] <;> linarith [Nat.cast_nonneg (α := ℝ) ls.length]

def nandLinks (bits : List Bool) : List Shared.Link :=
  bits.map fun b => ⟨.nand,b,by decide⟩

theorem nand40 (bits : List Bool) :
    (draws rows (nandLinks bits).length).real
        (Set.ofPred (failure t (nandLinks bits) reuse i j k l)) ≤
      ((gates reuse : ℝ) + bits.length)/2^40 := by
  simpa only [nandLinks,List.length_map] using depth40 rows t (nandLinks bits) reuse i j k l

end Feedback
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.Triple

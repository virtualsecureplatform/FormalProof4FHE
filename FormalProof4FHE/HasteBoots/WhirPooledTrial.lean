module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkConditional
public import FormalProof4FHE.HasteBoots.WhirCausalTrial

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPooledTrial
open InputIndexedOracle NativeTranscript MeasureTheory Finset
open WhirGoldFour (K)
open WhirJointQueries (Log Seed Nonce powInput queryInput coord budget)
open WhirSharedMachine (first seen history)
open WhirMerkleCache (past onset prefix_seen)
open WhirFoldTransfer (Attempt valid success capSet sample)
open WhirSharedShake (shift)
open ObservationReplay (footprint Replayable agrees_append)
open WhirCausalTrial (Packet observe event replay free Covered)
open scoped Classical
noncomputable section

variable {S R : Type} (step : S → OracleMachine.Command S R) (start : S)
    (q : ℕ) {t b k : ℕ} {u : World} {s : Seed} {n : Nonce}


def active (i : ℕ) := {v | CausalSeedExposure.request step (history step i start v).1 ≠ none}

def mass (μ : Measure World) (D : World → ℕ) := ∫⁻ w, (D w : ENNReal) ∂μ

theorem sum (D : World → ℕ) (md : Measurable D)
    (le : ∀ v i, v ∈ active step start i → i < D v) :
    ∑ i : Fin q, law (active step start i) ≤ mass law D := by
  let F := fun i : Fin q => fun v : World => if i.val < D v then (1 : ENNReal) else 0
  have one (i : Fin q) : law (active step start i) ≤ ∫⁻ v, F i v ∂law := by
    have m : MeasurableSet {v | i.val < D v} := measurableSet_lt measurable_const md
    have eq : F i = Set.indicator {v | i.val < D v} (fun _ => (1 : ENNReal)) := by
      funext v; simp [F,Set.indicator]
    rw [eq,lintegral_indicator m,setLIntegral_const,one_mul]
    exact measure_mono (fun v h => le v i h)
  refine (sum_le_sum (s := univ) (fun i _ => one i)).trans ?_
  rw [← lintegral_finsetSum _ (fun i _ =>
    Measurable.ite (measurableSet_lt measurable_const md) measurable_const measurable_const)]
  apply lintegral_mono
  intro v
  let s := univ.filter (fun i : Fin q => i.val < D v)
  have card : s.card ≤ D v := by
    rw [← card_range (D v)]
    apply card_le_card_of_injOn Fin.val
    · exact fun i hi => mem_range.mpr (mem_filter.mp hi).2
    · exact Fin.val_injective.injOn
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr card

variable (pick : ℕ → Packet (S ⊕ R) → Attempt b k) (w : K) (d t g A : ℕ)

theorem trial (i m : ℕ) (fits : b ≤ 64) :
    law (active step start i ∩ event step start pick w d t g A i m) ≤
      law (active step start i) *
      ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
  let f := fun p : Log (Packet (S ⊕ R)) => pick i p.1
  have h := WhirHonestWorkConditional.adaptive shift WhirSharedShake.shift_inj
    (past := observe step start i t m) (replay step start i t m)
    (active step start i) (by
      intro v u eq
      have same : (past step start i u).run = (past step start i v).run :=
        congrArg (fun x => x.1.1) eq
      have head := congrArg Prod.fst same
      change (history step i start u).1 = (history step i start v).1 at head
      simp only [active,Set.mem_ofPred_eq,head])
    (fun p => powInput (f p).seed (f p).nonce)
    (fun p => queryInput (f p).seed (f p).nonce t) t (2^(24-g)) fits
    (fun p => capSet w d A (f p)) _ (fun _ => WhirFoldTransfer.cap_card _ _ _ _)
  refine (measure_mono ?_).trans h
  exact fun v hv => ⟨hv.1,free step start i m hv.2.1 hv.2.2.1,hv.2.2.2⟩

theorem threshold (D : World → ℕ) (md : Measurable D)
    (le : ∀ v i, v ∈ active step start i → i < D v) (fits : b ≤ 64) :
    ∃ exc : Set World, law exc ≤ mass law D *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) ∧
      ∀ v ∉ exc, ∀ a, Covered step start q pick t a v → valid w d t g a v →
        A ≤ (sample w d a.word a.alpha a.target).card * 2^k := by
  let e (i : Fin q) := {v | ∀ᶠ m in Filter.atTop, v ∈ active step start i ∩ event step start pick w d t g A i m}
  refine ⟨⋃ i, e i,(measure_iUnion_fintype_le law e).trans ?_,?_⟩
  · have bound (i : Fin q) : law (e i) ≤ law (active step start i) *
        ENNReal.ofReal (budget (2^(24-g)) t b ((A-1)/2^k) : ℝ) := by
      let tails (n : ℕ) := {v | ∀ m ≥ n, v ∈ active step start i ∩ event step start pick w d t g A i m}
      have mono : Monotone tails := fun _ _ le _ h m hm => h m (le.trans hm)
      refine (measure_mono (t := ⋃ n, tails n) ?_).trans ?_
      · exact fun _ hv => Set.mem_iUnion.mpr (Filter.eventually_atTop.1 hv)
      rw [mono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (s := tails n) (fun _ hv => hv n le_rfl)).trans
        (trial step start pick w d t g A i n fits)
    refine (sum_le_sum (s := univ) (fun i _ => bound i)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum step start q D md le) bot_le
  intro v out a cov ok
  obtain ⟨i,h,probe,eq⟩ := cov
  by_contra miss
  apply out
  refine Set.mem_iUnion.mpr ⟨i,?_⟩
  filter_upwards [eq] with m hm
  refine ⟨?_,?_⟩
  · intro empty
    change CausalSeedExposure.request step (history step i start v).1 = none at empty
    rcases probe with hn|⟨hn,_⟩ <;> simp [first,empty] at hn
  simp only [event,Set.mem_ofPred_eq,hm]
  exact ⟨ok.1,h,WhirFoldTransfer.hit ok miss⟩

end
end FormalProof4FHE.HasteBoots.WhirPooledTrial

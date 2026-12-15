module
public import FormalProof4FHE.HasteBoots.WhirRoundMachine
public import FormalProof4FHE.HasteBoots.WhirFoldTransfer
public import FormalProof4FHE.HasteBoots.WhirPublicRounds

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirRoundProximity
open WhirRoundFold (bits lanesLog degreeLog root passing Data dimensions half correct)
open WhirGoldFour (K two)
open WhirFoldTransfer (sample encoded blocks vertices Draws Frame)
open WhirCosetEvaluation (domain inverses)
open WhirClassicalRounds (Certificate aux14)
open InputIndexedOracle MeasureTheory
open NativeRootMessage (Digest)
open WhirPriorScalars (Request View)
open scoped Classical
noncomputable section

variable (i : Fin 4)

/-- Coordinate thresholds from the four checked auxiliary certificates. -/
def threshold : Fin 4 → ℕ := ![62259,21626,5570,1489]

def minimum := blocks (threshold i) (lanesLog i)

def limit := minimum i - 2^degreeLog i

theorem certificate :
    ∃ (agr : ℚ) (c : Certificate (2^(bits i + lanesLog i)) (2^(degreeLog i + lanesLog i)) agr),
      WhirOrdinary.Checked c ∧ c.A = threshold i := by
  have ok := WhirOrdinary.all_checked.2.2.2.2
  fin_cases i
  · exact ⟨_,aux14 (0 : Fin 4),ok (0 : Fin 4),rfl⟩
  · exact ⟨_,aux14 (1 : Fin 4),ok (1 : Fin 4),rfl⟩
  · exact ⟨_,aux14 (2 : Fin 4),ok (2 : Fin 4),rfl⟩
  · exact ⟨_,aux14 (3 : Fin 4),ok (3 : Fin 4),rfl⟩

theorem geometry :
    bits i + lanesLog i ≤ 17 ∧ 2^(degreeLog i + lanesLog i) ≤ threshold i ∧
      limit i + (2^degreeLog i - 1) + 1 = minimum i := by
  fin_cases i <;> decide +kernel

theorem full : Function.Injective (domain (root i) (bits i + lanesLog i)) := by
  simpa using WhirCosetEvaluation.injective (b := bits i + lanesLog i) (k := 0)
    (w := root i) two (dimensions i).2.1 (dimensions i).1 (half i)

variable (x : Data i)

theorem sample_eq :
    sample (root i) (degreeLog i) x.blocks x.challenge x.target = passing i x := by
  ext
  simp only [sample,passing,Finset.mem_filter]
  exact and_congr_right fun _ => eq_comm

def matchesBlocks (a : ℕ → K) :=
  ∀ j ∈ passing i x, encoded (root i) (degreeLog i) (lanesLog i) a j = x.blocks j

theorem unique (many : minimum i ≤ (passing i x).card) (a b : ℕ → K)
    (ha : matchesBlocks i x a) (hb : matchesBlocks i x b) :
    ∀ j < 2^(degreeLog i + lanesLog i), a j = b j := by
  apply WhirFoldTransfer.unique _ (full i) (WhirFoldTransfer.expand (lanesLog i) (passing i x))
  · rw [WhirFoldTransfer.size]
    exact (geometry i).2.1.trans ((WhirFoldTransfer.blocks_iff
      (lt_of_lt_of_le (by positivity) (geometry i).2.1)).mp many)
  intro y hy
  obtain ⟨⟨j,k⟩,h,rfl⟩ := Finset.mem_image.mp hy
  have hj := (Finset.mem_product.mp h).1
  rw [WhirFoldTransfer.address]
  exact congrFun ((ha j hj).trans (hb j hj).symm) k

def recovered :=
  threshold i ≤ (passing i x).card * 2^lanesLog i ∧
    ∃ a, correct i x a ∧ matchesBlocks i x a ∧
      ∀ b, matchesBlocks i x b → ∀ j < 2^(degreeLog i + lanesLog i), a j = b j

structure Replay where
  profile : Digest
  r : ℕ
  plan : Fin r → Request
  read : Input → View r → Frame (2^bits i)

variable (p : Replay i) {S R : Type} (step : S → OracleMachine.Command S R)
  (start : S) (q : ℕ)

def recorded (u : World) :=
  Draws p.profile p.plan p.read u (WhirSharedMachine.history step q start u).2 (lanesLog i)
    (vertices (inverses (root i) (lanesLog i)) x.blocks) x.challenge

theorem recover :
    ∃ exc : Set World, law exc ≤ (q : ENNReal) * (1 / 2^189) ∧
    ∀ u ∉ exc, ∀ y : Data i, recorded i y p step start q u →
      minimum i ≤ (passing i y).card → recovered i y := by
  obtain ⟨agr,c,check,eq⟩ := certificate i
  have line := WhirOrdinary.gold_line c _ (full i) check.1 check.2.1 check.2.2.1 check.2.2.2
  rw [eq] at line
  have lo := (geometry i).2.1
  have pos : 0 < threshold i := lt_of_lt_of_le (by positivity) lo
  have small := WhirCosetEvaluation.injective two (dimensions i).2.1 (dimensions i).1 (half i)
  have compressed := WhirFoldTransfer.compressed (dimensions i).2.1 (half i) (full i)
    small (WhirFoldTransfer.needed lo) ((WhirFoldTransfer.blocks_iff pos).mp le_rfl) line
  obtain ⟨exc,sz,ok⟩ := WhirFoldTransfer.sequential p.profile p.plan p.read step start q compressed
  refine ⟨exc,sz.trans (WhirFoldTransfer.rate_bound q (geometry i).1),?_⟩
  intro u outside y earlier many
  have h := WhirFoldTransfer.extract two (dimensions i).2.1 (dimensions i).1 (half i)
    (WhirFoldTransfer.needed lo) y.blocks y.challenge (ok u outside _ _ _ earlier) y.target
    (by rw [sample_eq]; exact many)
  obtain ⟨a,yes,ag⟩ := h
  rw [sample_eq] at ag
  exact ⟨(WhirFoldTransfer.blocks_iff pos).mp many,a,yes,ag,fun b hb => unique i y many a b ag hb⟩

theorem close (h : recovered i x) :
    WhirFoldTransfer.close (root i) (degreeLog i) (threshold i)
      x.blocks x.challenge x.target := by
  obtain ⟨size,a,ok,ag,_⟩ := h
  apply WhirFoldTransfer.recover_close
  · refine ⟨a,ok,?_⟩
    rw [sample_eq]
    exact ag
  rwa [sample_eq]

variable {t g : ℕ} (cfg : WhirOodBinding.Config (bits i) (lanesLog i) (degreeLog i) t g)

def fromConfig : Replay i := ⟨cfg.profile,cfg.r,cfg.plan,cfg.read⟩

theorem of_block (u : World) (generator : cfg.w = root i)
    (s e : WhirSharedSumcheck.State K) (sz : s.size = 2^(degreeLog i + lanesLog i))
    (run : WhirPublicRounds.Block cfg u (WhirSharedMachine.history step q start u).2
      i.val x.blocks x.challenge s e) :
    recorded i x (fromConfig i cfg) step start q u := by
  have draws := (WhirPublicRounds.block_ok cfg u i.val step start _ _ _ _ sz run).2.1
  rw [generator] at draws
  exact draws

end
end FormalProof4FHE.HasteBoots.WhirRoundProximity

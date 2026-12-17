import FormalProof4FHE.LWE.GSWOneCircularComposeMass
import FormalProof4FHE.LWE.GSWOneCircularInteractionFamily

/-! # Exact simulation when either endpoint set contains a hidden LWE block -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sides
open Interaction Oriented Restriction Prediction Recycle GSWSelfKey

variable {q d m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def kept (S T : Groups d) :=
  Finset.univ.filter fun c : Triangle.Index d ↦
    (Half.pair c).1 ∉ S ∧ (Half.pair c).2 ∉ T

noncomputable def gap (S T : Groups d) := Color.value a χ K (kept S T)

variable (b : Plan d) (W : Groups (d.choose 2))

def mask (s : Bits d) : Masks q d N := fun i c ↦
  if c ∈ W then Oriented.change b a s (0 : Vec q N) i c else 0

def erased (W : Groups N) := fun c ↦ decide (c ∉ W)

omit [NeZero q] in
theorem phase (s : Bits d) (z : Vec q N) :
    vecMul (binaryEmbed s) (mask a b W s) + Triangle.signal a s +
      Half.noise a (erased W) z = Half.noise a (erased W) (z + High.offset s) := by
  funext c
  by_cases hc : c ∈ W
  · have ht := congrFun (Oriented.phase (q := q) b a s s 0) c
    simpa [vecMul, dotProduct, mask, hc, erased, Half.noise, Oriented.misses,
      Half.correction] using ht
  · have ht := congrFun (High.absorb a s z) c
    simpa [vecMul, dotProduct, mask, hc, erased, Half.noise, High.shift,
      Nat.lt_succ_of_lt c.isLt] using ht.symm

def translate (s : Bits d) (X : Raw) :=
  Half.fixed a K (erased W) (X.1 + mask a b W s, X.2)

theorem translated :
    evalDist (Pair.instanceDraw d N χ >>= fun x ↦ translate a K b W x.1 x.2) =
      evalDist (Triangle.source a χ d >>= Half.fixed a K (erased W)) := by
  simp only [Pair.instanceDraw, Triangle.source, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let E := (Equiv.addRight (mask (q := q) a b W s)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  unfold translate Half.fixed
  let Z := Equiv.addRight (High.offset (q := q) s)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross Z Z.bijective]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  have ha : rows (E A) = A + mask a b W s := rows.apply_symm_apply _
  rw [show Z z = z + High.offset s from rfl, ← phase]
  simp only [encode, batch, ha, vecMul_add]
  congr 3
  abel

variable {B : Groups d} (h : m ≤ B.card)

def padded := Prefix.padWith (layout h) (translate a K b W)

omit [NeZero q] in
theorem known (hw : ∀ c ∈ W, owner b c ∉ B) (s : Bits m) (u : Bits (d-m)) :
    mask (q := q) a b W (join (layout h) Bool (s,u)) =
      mask a b W (join (layout h) Bool (fun _ ↦ false,u)) := by
  ext i c
  by_cases hc : c ∈ W
  · have he := congrFun (independent h s u (fun _ ↦ false)) (owner b c)
    simp only [replace, ite_eq_right (hw c hc)] at he
    simp only [mask, change, he]
  · simp [mask, hc]

theorem padded_real (hw : ∀ c ∈ W, owner b c ∉ B) :
    evalDist (LearningWithErrors.realExperiment (binary m N χ) (padded a K b W h)) =
      evalDist (Triangle.source a χ d >>= Half.fixed a K (erased W)) := by
  refine Eq.trans (Prefix.realWith (layout h) χ (translate a K b W) ?_) (translated a χ K b W)
  intro s u
  funext X
  rw [translate, translate, known a b W h hw]

theorem padded_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary m N χ) (padded a K b W h)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold padded
  rw [Prefix.uniformWith]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits (d-m)) (by simp)]
  refine evalDist_bind_congr' _ fun u ↦ ?_
  let s := join (layout h) Bool (fun _ ↦ false,u)
  let E := Equiv.addRight ((mask a b W s,0) : Raw)
  have he (X : Raw) : E X = (X.1 + mask a b W s, X.2) := by simp [E, Prod.ext_iff]
  refine Eq.trans ?_ (Half.uniform_fixed a K (erased W))
  simpa only [he, translate, s] using! evalDist_bind_bijective_uniform_cross E E.bijective
    (Half.fixed a K (erased W))

def test (m : ℕ) (S T : Groups d) : BatchTranscript (ZMod q) m N → ProbComp Bool :=
  if hs : m ≤ S.card then padded a K (fun _ ↦ true) (kept S T) hs
  else if ht : m ≤ T.card then padded a K (fun _ ↦ false) (kept S T) ht
  else fun _ ↦ pure false

local notation "X" => LearningWithErrors.distr (binary m (d.choose 2) χ)
local notation "Y" => LearningWithErrors.uniformDistr (binary m (d.choose 2) χ)

theorem padded_delta (hw : ∀ c ∈ W, owner b c ∉ B) :
    Extrapolate.delta X Y (padded a K b W h) = Color.value a χ K W := by
  have hr := padded_real a χ K b W h hw
  have hu := padded_uniform a χ K b W h
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  unfold Extrapolate.delta Extrapolate.score Color.value Half.signed
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]
  rfl

theorem test_delta (S T : Groups d) (ht : m ≤ S.card ∨ m ≤ T.card) :
    Extrapolate.delta X Y (test a K m S T) = gap a χ K S T := by
  unfold test gap
  split
  · apply padded_delta
    intro c hc
    exact (Finset.mem_filter.mp hc).2.1
  · rw [dite_eq_left (ht.resolve_left ‹_›)]
    apply padded_delta
    intro c hc
    exact (Finset.mem_filter.mp hc).2.2

end FormalProof4FHE.LWE.GSWOneCircular.Sides

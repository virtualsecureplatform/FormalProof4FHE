module
public import FormalProof4FHE.HasteBoots.WhirHonestJointFold

@[expose] public section
/-! Make the same evidence available to the backward chain argument
for any circuit and proof selected by the separated preparatory program. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestJointChecks
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGroundQueries (answer)
open WhirHonestJointPlan (Setup joined)
open WhirHonestJointOod (fixed)
open WhirHonestAdaptiveRounds (Plan reached cfg sound residual capped)
open WhirRepresentative (Geometry final)
open WhirCausalQueries (Checks Enough pulled)
open WhirTrialCoverage (a3)
open WhirFoldTransfer (valid)
noncomputable section

variable {n m k g : ℕ} [NeZero k] {X : Type} (pre : OracleProgram.Program X)
    (choose : X → Setup n m k g) (pr ctx : Digest) (q : ℕ) (z : Geometry g)

def complete (v : Plan n m k g) (u : World) :=
  ∀ a p o tr, reached v u a p o tr →
    let c := final v.z v.pr v.pub v.q v.fuel v.init u
    Checks v.pr v.pub v.z v.q c a p o tr u ∧
    let last := a3 v.pr v.pub u c p tr
    valid (cfg v).last.w 6 34 g last u ∧ Enough (cfg v).last last

theorem assemble (v : Plan n m k g) (u : World) (outside : u ∉ residual v)
    (sampling : sound v u) (points : WhirHonestJointOod.good v u)
    (folds : WhirHonestJointFold.good v u) : complete v u := by
  intro a p o tr hit
  obtain ⟨t0,t1,t2,ok,enough⟩ := sampling a p o tr hit
  have clean := (not_not.mp (fun h => outside (.inl h) :
    ¬ ¬ WhirCausalTrace.Ready v.pr v.pub v.z v.q v.fuel v.init u)).2
  have fold := folds a p o tr hit
  exact ⟨⟨clean,points a p o tr hit,fold,t0,t1,t2,pulled fold.2.2.2 enough⟩,ok,enough⟩

private theorem combine {V : Type} (f : World → V) (risk : V → Set World)
    (cap pass check fold : V → World → Prop)
    (lim : ∀ u, cap (f u) u)
    (size : law {u | u ∈ risk (f u)} ≤ 1 / 2^369 + 1 / 2^163)
    (tests : ∃ e : Set World, law e ≤ WhirHonestAdaptiveRounds.price q g ∧
      ∀ u ∉ e, let v := f u; u ∉ risk v → cap v u → pass v u)
    (points : ∃ e : Set World, law e ≤ 1 / 2^132 ∧ ∀ u ∉ e, check (f u) u)
    (folds : ∃ e : Set World, law e ≤ 1 / 2^140 ∧ ∀ u ∉ e, fold (f u) u) :
    ∃ e : Set World, law e ≤ WhirCausalQueries.cost q g ∧
      ∀ u ∉ e, u ∉ risk (f u) ∧ pass (f u) u ∧ check (f u) u ∧ fold (f u) u := by
  obtain ⟨e,se,he⟩ := tests
  obtain ⟨b,sb,hb⟩ := points
  obtain ⟨c,sc,hc⟩ := folds
  refine ⟨((b ∪ c) ∪ {u | u ∈ risk (f u)}) ∪ e, (measure_union_le _ _).trans (add_le_add ?_ se),?_⟩
  · have overhead := WhirCausalQueries.overhead
    rw [zero_add] at overhead
    have small : 1 / (2 : ENNReal)^140 ≤ 1 / 2^132 :=
      ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by decide : 132 ≤ 140)) _
    have both : law (b ∪ c) ≤ 1 / 2^131 := by
      refine (measure_union_le _ _).trans ((add_le_add sb (sc.trans small)).trans (le_of_eq ?_))
      rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
        (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]
    exact (measure_union_le _ _).trans ((add_le_add both size).trans overhead)
  intro u out
  exact ⟨fun h => out (.inl (.inr h)),he u (fun h => out (.inr h)) (fun h => out (.inl (.inr h))) (lim u),
    hb u (fun h => out (.inl (.inl (.inl h)))),hc u (fun h => out (.inl (.inl (.inr h))))⟩

theorem withResidual (sep : WhirHonestNonceScope.Separated pre) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ WhirCausalQueries.cost q g ∧ ∀ u ∉ exc,
      u ∉ residual (joined pre (fixed choose z) pr ctx q (answer pre u)) ∧
      complete (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  let pick := joined pre (fixed choose z) pr ctx q
  have lim (u : World) : capped (pick (answer pre u)) q u := by
    let v := pick (answer pre u)
    exact WhirCausalQueries.within_all v.pr v.pub v.z v.q v.fuel v.init u
  obtain ⟨e,se,he⟩ := combine q (fun u => pick (answer pre u)) residual
    (fun v => capped v q) sound WhirHonestJointOod.good WhirHonestJointFold.good lim
    (WhirHonestJointPlan.reconstruction pre (fixed choose z) pr ctx q hq)
    (WhirHonestAdaptiveRounds.machine pre pick sep q)
    (WhirHonestJointOod.machine pre choose pr ctx q z hq)
    (WhirHonestJointFold.machine pre choose pr ctx q z hq)
  refine ⟨e,se,?_⟩
  intro u out
  obtain ⟨hr,hs,hp,hf⟩ := he u out
  exact ⟨hr,assemble _ u hr hs hp hf⟩

theorem machine (sep : WhirHonestNonceScope.Separated pre) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ WhirCausalQueries.cost q g ∧ ∀ u ∉ exc,
      complete (joined pre (fixed choose z) pr ctx q (answer pre u)) u := by
  obtain ⟨e,se,he⟩ := withResidual pre choose pr ctx q z sep hq
  exact ⟨e,se,fun u out => (he u out).2⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestJointChecks

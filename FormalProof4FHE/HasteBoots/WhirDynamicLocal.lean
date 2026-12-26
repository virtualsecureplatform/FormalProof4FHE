module
public import FormalProof4FHE.HasteBoots.WhirMultiSchedule
public import FormalProof4FHE.HasteBoots.WhirMultiService

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirDynamicLocal
open MeasureTheory InputIndexedOracle
open WhirMultiRead (Tape)
open WhirMultiObserve (Seen branch)
open WhirMultiRegistration (Public install)
open WhirMultiNative (good verifier)
open WhirMultiComplete (Job loss)
open WhirMultiHonest (Choice)
open WhirHonestNativePublic (Trusted)
open WhirHonestNativeConfig (Context)
open WhirHonestAdaptivePlan (cost value)
open WhirMultiInteraction (Strategy succeeds view)
open WhirMultiService (work)
open OracleProgram (Program)
open scoped Classical
noncomputable section

variable (t : Trusted) (c : Context) (j : Job)

-- Key roots stay fixed. Only the two source banks use the registration domain.
def publish (w : World) : Public :=
  (t.br,t.ks,WhirHonestNativeRegistry.rotation t j.x j.y w c.lc,
    WhirHonestNativeKeys.commitments t j.x j.y w c.rc)

theorem reuse (w : World) : install t (publish t c j w) = t := rfl

theorem seen : Seen (publish t c j) :=
  WhirMultiObserve.map (WhirMultiRegistration.visible t j.x j.y c.lc c.rc)
    (fun p => (t.br,t.ks,p.2.2))

theorem risk : law {w | ¬ good t j.x j.y (publish t c j w)} ≤ 1 / 2^460 := by
  refine (measure_mono ?_).trans ((WhirHonestNativeRootRisk.clean t j.x j.y c.lc c.rc).trans ?_)
  · intro w bad h
    apply bad
    constructor
    · intro i k eq
      have e := h.br (Set.mem_range_self i) (Set.mem_range_self k) eq
      have same := WhirHonestNativeRootBinding.slots
        (WhirHonestNativeRootBinding.distinct t j.x j.y w c.lc (WhirLiftCache.bound_inj c.lc e))
      subst k
      exact fun _ _ => rfl
    · intro i k eq
      have e := h.ks (Set.mem_range_self i) (Set.mem_range_self k) eq
      have same := WhirHonestNativeRootBinding.separate t j.x j.y w c.rc
        (WhirMultiProof.bound_inj c.rc e)
      subst k
      exact fun _ _ => rfl
  apply le_of_eq
  rw [WhirSeedOrder.risk,Nat.cast_pow,Nat.cast_ofNat,← mul_div_assoc,
    ENNReal.div_eq_div_iff (by positivity) (by finiteness) (by positivity) (by finiteness),
    ← pow_add,← pow_add,mul_one]

def decoder (p : Public) := verifier t j.x j.y c j.mem j.first j.second j.m j.tail j.u p

def exceptional (p : Public) (plan : Program Choice) :=
  toMeasurable law (loss t c j p plan)

def outage (p : Public) (plan : Program Choice) (w : World) :=
  ¬ good t j.x j.y p ∨ w ∈ exceptional t c j p plan

theorem deliver (p : Public) (plan : Program Choice) (w : World)
    (small : cost plan w ≤ 2^46) (ok : ¬ outage t c j p plan w) :
    WhirMultiSchedule.delivered t c j p plan w :=
  WhirMultiSchedule.success t c j p plan w
    (by by_contra h; exact ok (.inl h)) small
    (fun h => ok (.inr (subset_toMeasurable law _ h)))


abbrev Packet := Public × (Fin 23 → NativeRootMessage.Digest)

def packet (w : World) : Packet :=
  (publish t c j w,fun i =>
    (WhirHonestNativeRegistry.main t j.x j.y w c.lc).commit ⟨i.val,by omega⟩)

def roots (p : Packet) : WhirHonestNativeResult.Roots where
  coefficients i := p.2 ⟨i.val,by omega⟩
  inputs i := p.2 ⟨21+i.val,by omega⟩
  accumulators i := p.2 ⟨17+i.val,by omega⟩

theorem origin (w : World) : roots (packet t c j w) =
    WhirHonestNativeRegistry.binding t j.x j.y w c.lc := rfl

theorem visible : Seen (packet t c j) := by
  refine WhirMultiObserve.pair (seen t c j) (WhirMultiObserve.array ?_)
  intro i
  simp only [WhirHonestNativeRegistry.main,WhirHonestNativeRegistry.group,
    dite_eq_left (show i.val < 23 from i.isLt)]
  exact WhirMultiRegistration.left _ _ _ _

theorem localRisk (plan : Packet → Program Choice) (attack : Packet → Strategy) (W : ℕ) :
    (law.prod law) {z | let p := packet t c j z.1
                        let v := decoder t c j p.1
                        outage t c j p.1 (plan p) z.2 ∨
                          succeeds v.profile v.parse z (attack p) (work W)} ≤
      ((W+2 : ℕ) : ENNReal) / 2^128 := by
  let E := {z : Tape | z.2 ∈ exceptional t c j (packet t c j z.1).1 (plan (packet t c j z.1))}
  have m : MeasurableSet E :=
    branch (f := fun z : Tape => packet t c j z.1) (fun p => measurable_fst (visible t c j p))
      (fun p z => z.2 ∈ exceptional t c j p.1 (plan p))
      fun p => measurable_snd (measurableSet_toMeasurable law _)
  have le : (law.prod law) E ≤ 1 / 2^128 := by
    rw [Measure.prod_apply m]
    refine (lintegral_mono (g := fun _ => 1 / 2^128) ?_).trans (by simp)
    intro u
    change law (toMeasurable law (loss t c j (packet t c j u).1 (plan (packet t c j u)))) ≤ 1 / 2^128
    rw [measure_toMeasurable]
    exact WhirMultiComplete.online ..
  let F := WhirMultiCompose.failure (packet t c j) (fun p => good t j.x j.y p.1)
    (fun p => decoder t c j p.1) attack (work W)
  have hf : (law.prod law) F ≤ ((W+1 : ℕ) : ENNReal) / 2^128 :=
    WhirMultiCompose.joint _ _ _ _ (visible t c j) (risk t c j) _ (by omega)
      _ (WhirMultiService.down _) (by
        intro r parse s size
        exact (WhirMultiService.valid W r parse s size).trans
          (ENNReal.div_le_div_right (by exact_mod_cast (show W-1 ≤ W+1-1 by omega)) _))
  refine (measure_mono ?_).trans ((measure_union_le F E).trans ((add_le_add hf le).trans ?_))
  · rintro z ((h|h)|h)
    · exact .inl (.inl ⟨h,Set.mem_univ _⟩)
    · exact .inr h
    · exact .inl (.inr (by exact h))
  · rw [← ENNReal.add_div,← Nat.cast_one (R := ENNReal),← Nat.cast_add]

end
end FormalProof4FHE.HasteBoots.WhirDynamicLocal

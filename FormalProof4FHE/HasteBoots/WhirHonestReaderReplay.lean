module
public import FormalProof4FHE.HasteBoots.WhirHonestReaderFixed

@[expose] public section
/-! Reuse the lookup transcript after replacing both readers.
Keep the original prelude fields, even if the gate root changes. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestReaderReplay
open InputIndexedOracle NativeTranscript
open WhirFixedAssignment (Fixed compiled)
open WhirHonestPackageRun (InputPlan)
open WhirOodBinding (Auxiliary)
open WhirHonestLayout (Layout)
open WhirHonestEarlyRoots (Separate stable producer)
open WhirHonestReaderFixed (fixed recipe plans)
open WhirHonestCompiledWriter (commitments)
open WhirHonestCompiledFields (br ks)
open WhirHonestCommitPlan (Fields)
open WhirHonestFourRoots (Roots)
open WhirHonestMatchedSampling (produce Compatible)
open WhirHonestPackageSampler (left right)
open WhirHonestGuardedProducer (checked keep)
open WhirHonestDenominatorPair (GoodPair)
noncomputable section

variable {S R : Type} {q g : ℕ} (aux : Auxiliary S R q g) (l : Layout)
    (w : World) (u : Fixed) (x : InputPlan u)

theorem roots (sep : Separate l) (i : Fin 4) (hi : i ≠ 3) :
    commitments (fixed w u) (recipe w u x) w aux l i = commitments u x w aux l i := by
  unfold commitments
  erw [(plans w u x).1,(plans w u x).2]
  let f := fixed w u
  exact (stable aux l w (compiled f) f.aux (br f (left x)) (ks f (right x)) sep i hi).trans
    (stable aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) sep i hi).symm

variable (fields : Roots → Fields u.base.index u.base.k)

def frozen (_ : Roots) := fields (commitments u x w aux l)

theorem replay (sep : Separate l) (attempts : ℕ) :
    produce aux l (fixed w u) (recipe w u x) (frozen aux l w u x fields) w attempts =
      produce aux l u x fields w attempts := by
  let a := u.aux
  let y := recipe w u x
  let v := commitments u x w aux l
  let h := fields v
  let b := x.base.job.layout.plan.left
  let d := x.base.job.layout.plan.right
  refine (producer a u.base.d u.base.fuel attempts y h _ v b d
    (roots aux l w u x sep)).trans ?_
  have eq : WhirHonestProducerPair.generate u.base.d u.base.fuel attempts a y h v b d =
      WhirHonestProducerPair.generate u.base.d u.base.fuel attempts a x h v b d := by
    unfold WhirHonestProducerPair.generate WhirHonestProducerPair.br WhirHonestProducerPair.ks y
    rw [(plans w u x).1,(plans w u x).2]
    rfl
  have guard : keep a y = keep a x := by
    funext out
    have good : GoodPair a y out = GoodPair a x out := by
      unfold GoodPair y
      rw [(plans w u x).1,(plans w u x).2]
      rfl
    unfold keep
    by_cases yes : GoodPair a x out
    · rw [ite_eq_left (Eq.mpr good yes),ite_eq_left yes]
      rfl
    · rw [ite_eq_right (fun h => yes (Eq.mp good h)),ite_eq_right yes]
      rfl
  unfold produce checked
  rw [eq,guard]
  rfl

theorem compatible (sep : Separate l) (ok : Compatible aux l u x fields w) :
    Compatible aux l (fixed w u) (recipe w u x) (frozen aux l w u x fields) w := by
  intro out obs run
  rw [replay aux l w u x fields sep] at run
  obtain ⟨bl,dr⟩ := ok out obs run
  exact ⟨(WhirHonestReaderBranch.compatible u.base.d u.base.fuel w u.base.l _ x.base.left _).mpr bl,
    (WhirHonestReaderBranch.compatible u.base.d u.base.fuel w u.base.z _ x.base.right _).mpr dr⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderReplay

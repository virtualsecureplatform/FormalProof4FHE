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

theorem roots (sep : Separate l) (i : Fin 4) (hi : i ≠ 3) (t : World := w) :
    commitments (fixed t u) (recipe t u x) w aux l i = commitments u x w aux l i := by
  unfold commitments
  erw [(plans t u x).1,(plans t u x).2]
  let f := fixed t u
  exact (stable aux l w (compiled f) f.aux (br f (left x)) (ks f (right x)) sep i hi).trans
    (stable aux l w (compiled u) u.aux (br u (left x)) (ks u (right x)) sep i hi).symm

variable (fields : Roots → Fields u.base.index u.base.k)

def frozen (_ : Roots) := fields (commitments u x w aux l)

theorem seeded (sep : Separate l) (attempts : ℕ) (t : World)
    (h : Fields u.base.index u.base.k) (b : WhirGkrLayout.Chain u.base.br u.base.n u.base.m)
    (d : WhirGkrLayout.Chain u.base.ks u.base.n u.base.m) :
    checked u.base.d u.base.fuel attempts u.aux (recipe t u x) h
      (commitments (fixed t u) (recipe t u x) w aux l) b d =
    checked u.base.d u.base.fuel attempts u.aux x h (commitments u x w aux l) b d := by
  let a := u.aux
  let y := recipe t u x
  let v := commitments u x w aux l
  refine (producer a u.base.d u.base.fuel attempts y h _ v b d
    (fun i hi => roots aux l w u x sep i hi t)).trans ?_
  have eq : WhirHonestProducerPair.generate u.base.d u.base.fuel attempts a y h v b d =
      WhirHonestProducerPair.generate u.base.d u.base.fuel attempts a x h v b d := by
    unfold WhirHonestProducerPair.generate WhirHonestProducerPair.br WhirHonestProducerPair.ks y
    rw [(plans t u x).1,(plans t u x).2]
    rfl
  have guard : keep a y = keep a x := by
    funext out
    have good : GoodPair a y out = GoodPair a x out := by
      unfold GoodPair y
      rw [(plans t u x).1,(plans t u x).2]
      rfl
    unfold keep
    by_cases yes : GoodPair a x out
    · rw [ite_eq_left (Eq.mpr good yes),ite_eq_left yes]
      rfl
    · rw [ite_eq_right (fun h => yes (Eq.mp good h)),ite_eq_right yes]
      rfl
  unfold checked
  rw [eq,guard]
  rfl

theorem replay (sep : Separate l) (attempts : ℕ) (t : World := w) :
    produce aux l (fixed t u) (recipe t u x) (frozen aux l w u x fields) w attempts =
      produce aux l u x fields w attempts :=
  seeded aux l w u x sep attempts t _ _ _

theorem compatible (sep : Separate l) (ok : Compatible aux l u x fields w) (t : World := w) :
    Compatible aux l (fixed t u) (recipe t u x) (frozen aux l w u x fields) w := by
  intro out obs run
  rw [replay aux l w u x fields sep 1 t] at run
  obtain ⟨bl,dr⟩ := ok out obs run
  exact ⟨(WhirHonestReaderBranch.compatible u.base.d u.base.fuel t u.base.l _ x.base.left _).mpr bl,
    (WhirHonestReaderBranch.compatible u.base.d u.base.fuel t u.base.z _ x.base.right _).mpr dr⟩

end
end FormalProof4FHE.HasteBoots.WhirHonestReaderReplay

module
public import FormalProof4FHE.HasteBoots.WhirReaderRisk

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirPrefixRisk
open InputIndexedOracle NativeTranscript MeasureTheory
open WhirMultiProof (Cache)
open WhirAuxFork (Parent)
open WhirForkPath (Public)
open WhirForkVerifier (Wire Output)
open WhirForkExecution (Check)
open WhirContinuation (Trace)
open WhirRepresentative (Geometry empty program final Reached step first second third)
open WhirReaderRisk (Readers Initial Points packet late miss risk)
open WhirDecodedReader (Extension)
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {g n m k : ℕ} (z : Geometry g) (pr : Digest) [NeZero k] (pub : Public n m k)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

abbrev Slot := Fin 4 × Input

def keys (p : Wire k) (o : Output k) (tr : Trace) : Fin 4 → Input :=
  ![o.preEta,first p o tr,second p o tr,third p o tr]

def fits (c f : Cache) (a : Parent) (p : Wire k) (o : Output k) (_ : Trace) :
    Fin 4 → Prop :=
  ![Initial pr pub ⟨fun _ => f,fun _ => f,fun _ => f,fun _ => f⟩ c a p o,
    Extension pub.ctx 1 c f p.proof.initial.msg.nextRoot 13 3,
    Extension pub.ctx 2 c f p.proof.second.msg.nextRoot 12 3,
    Extension pub.ctx 3 c f p.proof.third.msg.nextRoot 13 1]

def failure (x : Slot) (f : Cache) := {w |
  ∃ a p o tr, Reached z pr pub q fuel init w a p o tr ∧ keys p o tr x.1 = x.2 ∧
    ¬ fits pr pub (final z pr pub q fuel init w) f a p o tr x.1}

def localRisk (x : Slot) := ⨅ f, law (failure z pr pub q fuel init x f)

theorem localMin (x : Slot) :
    ∃ f, law (failure z pr pub q fuel init x f) = localRisk z pr pub q fuel init x := by
  have det (f : Cache) (u v : World)
      (eq : packet z pr pub q fuel init u = packet z pr pub q fuel init v)
      (h : u ∈ failure z pr pub q fuel init x f) : v ∈ failure z pr pub q fuel init x f := by
    obtain ⟨a,p,o,tr,hit,key,no⟩ := h
    obtain ⟨done,same⟩ := WhirReaderRisk.replay z pr pub q fuel init eq hit
    exact ⟨a,p,o,tr,done,key,fun yes => no (same.symm ▸ yes)⟩
  simpa only [Set.empty_union,localRisk] using
    WhirFiniteExecution.minimum (step k) (program pr pub q fuel init (empty z)) q
      (failure z pr pub q fuel init x) ∅ det

def assemble (f : Slot → Cache) : Readers :=
  ⟨fun xs => f (0,xs),fun xs => f (1,xs),fun xs => f (2,xs),fun xs => f (3,xs)⟩

theorem cover (f : Slot → Cache) :
    miss z pr pub q fuel init (assemble f) ⊆ ⋃ x, failure z pr pub q fuel init x (f x) := by
  rintro w ⟨a,p,o,tr,hit,no⟩
  by_contra h
  have yes (j : Fin 4) :
      fits pr pub (final z pr pub q fuel init w) (f (j,keys p o tr j)) a p o tr j := by
    by_contra bad
    exact h (Set.mem_iUnion.mpr ⟨(j,keys p o tr j),a,p,o,tr,hit,rfl,bad⟩)
  exact no ⟨yes 0,yes 1,yes 2,yes 3⟩

theorem sum_bound : risk z pr pub q fuel init ≤
    law (late z pr pub q fuel init) + ∑' x, localRisk z pr pub q fuel init x := by
  choose f h using localMin z pr pub q fuel init
  refine (WhirReaderRisk.upper z pr pub q fuel init (assemble f)).trans
    ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_mono (cover z pr pub q fuel init f)).trans ((measure_iUnion_le _).trans ?_)
  exact le_of_eq (tsum_congr h)

def reaches (x : Slot) := {w | ∃ a p o tr,
  Reached z pr pub q fuel init w a p o tr ∧ keys p o tr x.1 = x.2}

theorem measurable {s : Set World}
    (h : ∀ u v, packet z pr pub q fuel init u = packet z pr pub q fuel init v →
      u ∈ s → v ∈ s) : MeasurableSet s := by
  let f := packet z pr pub q fuel init
  have count : (f '' s).Countable :=
    (WhirFiniteExecution.packets (step k) (program pr pub q fuel init (empty z)) q).countable.mono
      (Set.image_subset_range _ _)
  have eq : s = ⋃ y ∈ f '' s, {w | f w = y} := by
    ext v
    constructor
    · exact fun hv => Set.mem_biUnion ⟨v,hv,rfl⟩ rfl
    · intro hv
      obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := Set.mem_iUnion₂.mp hv
      exact h u v (Eq.symm he) hu
  rw [eq]
  apply MeasurableSet.biUnion count
  rintro _ ⟨u,_,rfl⟩
  exact ObservationReplay.fiber_measurable
    (WhirMerkleCache.replay (step k) (program pr pub q fuel init (empty z)) q) u

theorem reaches_measurable (x : Slot) : MeasurableSet (reaches z pr pub q fuel init x) := by
  apply measurable z pr pub q fuel init
  rintro u v eq ⟨a,p,o,tr,ok,key⟩
  exact ⟨a,p,o,tr,(WhirReaderRisk.replay z pr pub q fuel init eq ok).1,key⟩

theorem failure_measurable (x : Slot) (f : Cache) :
    MeasurableSet (failure z pr pub q fuel init x f) := by
  apply measurable z pr pub q fuel init
  rintro u v eq ⟨a,p,o,tr,ok,key,no⟩
  obtain ⟨done,same⟩ := WhirReaderRisk.replay z pr pub q fuel init eq ok
  exact ⟨a,p,o,tr,done,key,fun yes => no (same.symm ▸ yes)⟩

def score (x : Slot) (v : World) :=
  law (failure z pr pub q fuel init x (final z pr pub q fuel init v))

theorem score_measurable (x : Slot) : Measurable (score z pr pub q fuel init x) := by
  intro s _
  apply measurable z pr pub q fuel init
  intro u v eq hu
  have same : final z pr pub q fuel init u = final z pr pub q fuel init v :=
    (WhirMerkleCache.stable (step k) (program pr pub q fuel init (empty z)) (le_refl q) v u eq).2
  simp only [Set.mem_preimage,score,← same] at hu ⊢
  exact hu

/-- Draw the comparison cache from a second successful run at this prefix.
Only that run is normalized. The first run retains its original mass. -/
def pair (x : Slot) :=
  let s := reaches z pr pub q fuel init x
  (∫⁻ v in s, score z pr pub q fuel init x v ∂law) / law s

theorem comparison (x : Slot) :
    localRisk z pr pub q fuel init x ≤ pair z pr pub q fuel init x := by
  let s := reaches z pr pub q fuel init x
  by_cases zero : law s = 0
  · have sub : failure z pr pub q fuel init x (fun _ => none) ⊆ s := by
      rintro w ⟨a,p,o,tr,ok,key,_⟩
      exact ⟨a,p,o,tr,ok,key⟩
    exact (iInf_le (fun f => law (failure z pr pub q fuel init x f)) (fun _ => none)).trans
      ((measure_mono sub).trans (zero.le.trans bot_le))
  unfold pair
  dsimp only
  rw [ENNReal.le_div_iff_mul_le (Or.inl zero) (Or.inl (measure_ne_top law s))]
  have le : (∫⁻ _ : World in s, localRisk z pr pub q fuel init x ∂law) ≤
      ∫⁻ v in s, score z pr pub q fuel init x v ∂law :=
    lintegral_mono fun v => iInf_le (fun f => law (failure z pr pub q fuel init x f))
      (final z pr pub q fuel init v)
  simpa only [lintegral_const,Measure.restrict_apply_univ] using le

theorem bound : risk z pr pub q fuel init ≤
    law (late z pr pub q fuel init) + ∑' x, pair z pr pub q fuel init x :=
  (sum_bound z pr pub q fuel init).trans
    (add_le_add le_rfl (ENNReal.tsum_le_tsum (comparison z pr pub q fuel init)))

theorem unique {w : World} {j : Fin 4} {xs ys : Input}
    (hx : w ∈ reaches z pr pub q fuel init (j,xs))
    (hy : w ∈ reaches z pr pub q fuel init (j,ys)) : xs = ys := by
  obtain ⟨a,p,o,tr,⟨ha,ht⟩,ex⟩ := hx
  obtain ⟨b,p',o',tr',⟨hb,ht'⟩,ey⟩ := hy
  unfold WhirRepresentative.Accepted at ha hb
  rw [ha] at hb
  simp only [Sum.inr.injEq,Option.some.injEq,Prod.mk.injEq] at hb
  obtain ⟨rfl,rfl,rfl⟩ := hb
  obtain rfl := Option.some.inj (ht.symm.trans ht')
  exact ex.symm.trans ey

theorem finite : {x | (reaches z pr pub q fuel init x).Nonempty}.Finite := by
  let s := {x | (reaches z pr pub q fuel init x).Nonempty}
  have ex (x : s) : ∃ w, w ∈ reaches z pr pub q fuel init x.val := x.property
  choose w hw using ex
  let f := packet z pr pub q fuel init
  let _ : Fintype (Set.range f) :=
    (WhirFiniteExecution.packets (step k) (program pr pub q fuel init (empty z)) q).fintype
  let code := fun x : s => (x.val.1,Set.rangeFactorization f (w x))
  have inj : Function.Injective code := by
    intro x y eq
    have j : x.val.1 = y.val.1 := congrArg (fun a : Fin 4 × Set.range f => a.1) eq
    have same : f (w x) = f (w y) := congrArg (fun a : Fin 4 × Set.range f => a.2.val) eq
    obtain ⟨a,p,o,tr,hit,key⟩ := hw x
    have again := (WhirReaderRisk.replay z pr pub q fuel init same hit).1
    have sub : w y ∈ reaches z pr pub q fuel init (y.val.1,x.val.2) :=
      ⟨a,p,o,tr,again,j ▸ key⟩
    exact Subtype.ext (Prod.ext j (unique z pr pub q fuel init sub (hw y)))
  exact Set.finite_coe_iff.mp (Finite.of_injective code inj)

theorem mass (j : Fin 4) : (∑' xs, law (reaches z pr pub q fuel init (j,xs))) ≤ 1 := by
  have disj : Pairwise (fun x y => Disjoint (reaches z pr pub q fuel init (j,x))
      (reaches z pr pub q fuel init (j,y))) :=
    fun _ _ ne => Set.disjoint_left.mpr fun _ a b => ne (unique z pr pub q fuel init a b)
  rw [← measure_iUnion disj (fun x => reaches_measurable z pr pub q fuel init (j,x))]
  exact prob_le_one

/-- Each reader location is used at most once per accepted execution.
The rate scales with the four locations, independently of the number of keys. -/
theorem rate (e : ENNReal)
    (small : ∀ x, pair z pr pub q fuel init x ≤ law (reaches z pr pub q fuel init x) * e) :
    risk z pr pub q fuel init ≤ law (late z pr pub q fuel init) + 4 * e := by
  refine (bound z pr pub q fuel init).trans (add_le_add le_rfl ?_)
  rw [ENNReal.tsum_prod',tsum_fintype]
  calc
    _ ≤ ∑ _ : Fin 4, e := by
      refine Finset.sum_le_sum fun j _ => ?_
      refine (ENNReal.tsum_le_tsum (fun x => small (j,x))).trans ?_
      rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left (mass z pr pub q fuel init j) e).trans (one_mul e).le
    _ = _ := by simp

end
end FormalProof4FHE.HasteBoots.WhirPrefixRisk

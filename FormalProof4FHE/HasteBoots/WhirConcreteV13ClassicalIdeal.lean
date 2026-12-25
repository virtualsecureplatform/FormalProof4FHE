module
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalSimulation
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalPartition
public import FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalVisible

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalIdeal
open InputIndexedOracle MeasureTheory
open WhirDynamicScript (Salt Reply Op)
open WhirDynamicGame (Entry Registry Realization decideReply advance)
open WhirConcreteV13Protocol (Pair Pads Command Client encode compile)
open WhirConcreteV13Profile (config)
open WhirHonestNativePublic (Trusted)
open WhirHonestStreamDesign (Request)
open WhirConcreteV13ClassicalDomain (Raw route session outside)
open scoped Classical
noncomputable section

open WhirConcreteV13ClassicalMachine (Machine Output run)
open WhirConcreteV13ClassicalCost (work)
open WhirConcreteV13ClassicalCompiler (simulate)
open WhirConcreteV13ClassicalVisible (exception key measured)
open WhirConcreteV13ClassicalPartition (extract)
open WhirConcreteV13Key (Coins)
open WhirDynamicSecurity (experiment)
open WhirDynamicFiber (iid)
open WhirDynamicScript (dist)
open WhirPooledJoint (event risk)
variable {n : ℕ} {S : Type} (fit : n ≤ 2^64) (pads : Fin n → Pads)
    (m : Machine n S) (a : Coins) (fuel : ℕ) (s : S)

def play (x : Raw n) : Output n S :=
  run (key a x.2) pads (session fit x) x.2 m fuel s (fun _ => none)

def failure (W : ℕ) := {x : Raw n |
  (play fit pads m a fuel s x).bad ∧ work (play fit pads m a fuel s x).trace ≤ W}

/-- Extending the clock never retracts an obligation on a paid prefix. -/
theorem shorten (t : Trusted) (u : World) (z : Realization n)
    (j k : ℕ) (le : j ≤ k) (state : S) (d : Registry n) (W : ℕ)
    (ok : WhirConcreteV13Pooled.safe t pads z (simulate fit t u m k state) d W) :
    WhirConcreteV13Pooled.safe t pads z (simulate fit t u m j state) d W := by
  induction j generalizing k state d W with
  | zero => trivial
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      have sub := Nat.le_of_succ_le_succ le
      rw [simulate] at ok ⊢
      cases h : m state <;> simp only [h] at ok
      · exact ok
      · exact ih k sub _ _ _ ok
      · exact ih k sub _ _ _ ok
      · rename_i msg off len next
        dsimp only
        cases r : route fit msg <;> simp only [r] at ok
        · exact ih k sub _ _ _ ok
        · intro paid
          exact ⟨(ok paid).1,ih k sub _ _ _ (ok paid).2⟩
      · intro paid
        exact ⟨(ok paid).1,ih k sub _ _ _ (ok paid).2⟩
      · intro paid
        exact ⟨(ok paid).1,ih k sub _ _ _ (ok paid).2⟩

def window (W : ℕ) := {x : Raw n | ∃ j ≤ fuel, x ∈ failure fit pads m a j s W}

theorem reduction (W : ℕ) (x : Raw n) (v : World)
    (bad : x ∈ window fit pads m a fuel s W) :
    extract fit (x,v) ∈ exception fit pads m a fuel s W := by
  let pk := key a x.2
  let g := simulate fit pk (outside fit v x.2) m fuel s
  have eq : key a (outside fit v x.2) = pk :=
    congrArg (WhirConcreteV13Setup.setup a) (WhirConcreteV13ClassicalDomain.keyTape fit v x.2)
  change session fit x ∈ event (key a (outside fit v x.2)) config
    (compile pads (simulate fit (key a (outside fit v x.2)) (outside fit v x.2) m fuel s)) W
  rw [eq]
  by_contra no
  have ok := WhirConcreteV13Pooled.refineRun pk pads (session fit x) g (fun _ => none)
    W (fun i h => no ⟨i,h⟩)
  obtain ⟨j,le,h⟩ := bad
  have cut := shorten fit pads m pk (outside fit v x.2) (session fit x) j fuel le
    s (fun _ => none) W ok
  exact WhirConcreteV13ClassicalSimulation.sound fit pk pads x v m j s _ W h.2 cut h.1

theorem transfer (W : ℕ) (b : ENNReal)
    (h : ∀ pk (g : Client n), iid dist n (event pk config (compile pads g) W) ≤ b) :
    experiment n (window fit pads m a fuel s W) ≤ b := by
  let E := exception fit pads m a fuel s W
  have le : (law.prod (iid dist n)) E ≤ b :=
    WhirDynamicFiber.sections law (iid dist n) E (measured fit pads m a fuel s W)
      b (fun u => h (key a u) (simulate fit (key a u) u m fuel s))
  have p := (WhirConcreteV13ClassicalPartition.split fit).measure_preimage_le E
  have sub : window fit pads m a fuel s W ×ˢ (Set.univ : Set World) ⊆ extract fit ⁻¹' E :=
    fun x hx => reduction fit pads m a fuel s W x.1 x.2 hx.1
  have q := (measure_mono sub).trans (p.trans le)
  rwa [Measure.prod_prod,measure_univ,mul_one] at q

theorem security (W : ℕ) :
    experiment n (window fit pads m a fuel s W) ≤ (W : ENNReal) / 2^128 := by
  by_cases hi : W ≤ 2^128
  · exact transfer fit pads m a fuel s W _ fun pk g => WhirPooledFull.joint pk config (compile pads g) fit W hi
  · have prob : IsProbabilityMeasure (experiment n) := by unfold experiment iid; infer_instance
    refine prob_le_one.trans ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),one_mul]
    exact_mod_cast (le_of_not_ge hi)

theorem sharp (W : ℕ) (hi : W ≤ 2^48) :
    experiment n (window fit pads m a fuel s W) ≤ risk W :=
  transfer fit pads m a fuel s W _ fun pk g => WhirPooledJoint.joint pk config (compile pads g) W hi

def ever (W : ℕ) := {x : Raw n | ∃ j, x ∈ failure fit pads m a j s W}

/-- Even an adaptively stopped run needs no fixed local time bound. -/
theorem anytime (W : ℕ) :
    experiment n (ever fit pads m a s W) ≤ (W : ENNReal) / 2^128 := by
  let E := fun k => window fit pads m a k s W
  have mono : Monotone E := by
    rintro i j le x ⟨l,h,bad⟩
    exact ⟨l,h.trans le,bad⟩
  have sub : ever fit pads m a s W ⊆ ⋃ i, E i := by
    rintro x ⟨l,h⟩
    exact Set.mem_iUnion.mpr ⟨l,l,le_rfl,h⟩
  refine (measure_mono sub).trans ?_
  rw [mono.measure_iUnion]
  exact iSup_le fun j => security fit pads m a j s W

end
end FormalProof4FHE.HasteBoots.WhirConcreteV13ClassicalIdeal

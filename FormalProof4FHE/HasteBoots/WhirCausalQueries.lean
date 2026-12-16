module
public import FormalProof4FHE.HasteBoots.WhirHonestRankedTrial
public import FormalProof4FHE.HasteBoots.WhirTrialCoverage

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirCausalQueries
open InputIndexedOracle NativeTranscript MeasureTheory
open NativeRootMessage (Digest)
open WhirGoldFour (K)
open WhirForkVerifier (Wire Output)
open WhirForkPath (Public)
open WhirForkExecution (Check)
open WhirAuxFork (Parent)
open WhirMultiProof (Cache)
open WhirRepresentative (Geometry step final Reached)
open WhirCausalTrace (prog Ready)
open WhirContinuation (Trace)
open WhirTrialCoverage (aux a0 a1 a2 a3 read0 read1 read2 read3)
open WhirFoldTransfer (Attempt sample valid close)
open WhirOodBinding (Config Pulled)
open WhirJointQueries (budget)
noncomputable section

variable {S R : Type} {b j d t g n m k : ℕ}

def price (g b j t a : ℕ) := budget (2^(24-g)) t b ((a-1)/2^j)
def sumPrice (g : ℕ) :=
  (price g 15 2 106 62259 + price g 13 3 78 21626) +
  (price g 12 3 47 5570 + price g 13 1 34 1489)

theorem nonneg (g b j t a : ℕ) : 0 ≤ price g b j t a := by
  unfold price budget
  positivity

def cost (q g : ℕ) := 1 / (2 : ENNReal)^130 + (q : ENNReal) * ENNReal.ofReal (sumPrice g : ℝ)

theorem numeric (q : ℕ) (grind : g = 17 ∨ g = 18) (hq : q ≤ 2^46) :
    cost q g ≤ 1 / 2^(67+g) := by
  have bound : (1/2^130 : ℚ) + 2^46 * sumPrice g ≤ 1 / 2^(67+g) := by
    rcases grind with rfl | rfl <;> decide +kernel
  have pos : 0 ≤ (sumPrice g : ℝ) := by
    exact_mod_cast add_nonneg (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
      (add_nonneg (nonneg _ _ _ _ _) (nonneg _ _ _ _ _))
  have h := WhirRomSecurity.ofReal_rat_le_of_le bound
  push_cast at h
  rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by positivity)] at h
  simp only [ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^130),
    ENNReal.ofReal_div_of_pos (by positivity : (0:ℝ) < 2^(67+g)),
    ENNReal.ofReal_one,ENNReal.ofReal_pow (by positivity : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hq : (q : ENNReal) ≤ 2^46) bot_le)).trans h

def Enough (cfg : Config b j d t g) (a : Attempt b j) :=
  cfg.cert.A ≤ (sample cfg.w d a.word a.alpha a.target).card * 2^j

def Tested (cfg : Config b j d t g) (a : Attempt b j) (u : World) :=
  valid cfg.w d t g a u → Enough cfg a

theorem bound (stepFn : S → OracleMachine.Command S R) (start : S) (q : ℕ)
    (cfg : Config b j d t g) (pick : ℕ → WhirCausalTrial.Packet (S ⊕ R) → Attempt b j) :
    ∃ e : Set World, law e ≤ (q : ENNReal) * ENNReal.ofReal (price g b j t cfg.cert.A : ℝ) ∧
      ∀ u ∉ e, ∀ a, WhirCausalTrial.Covered stepFn start q pick t a u → Tested cfg a u :=
  WhirCausalTrial.threshold stepFn start q pick cfg.w d t g cfg.cert.A
    (by have := cfg.params.2.1; omega)

theorem ranked_bound (stepFn : S → OracleMachine.Command S R) (start : S) (q limit : ℕ)
    (cfg : Config b j d t g) (pick : ℕ → WhirCausalTrial.Packet (S ⊕ R) → Attempt b j) :
    ∃ e : Set World, law e ≤ (limit : ENNReal) * ENNReal.ofReal (price g b j t cfg.cert.A : ℝ) ∧
      ∀ u ∉ e, WhirHonestRankedTrial.count stepFn start q t u ≤ limit → ∀ a, WhirCausalTrial.Covered stepFn start q pick t a u → Tested cfg a u :=
  WhirHonestRankedTrial.threshold stepFn start q pick cfg.w d t g cfg.cert.A limit
    (by have := cfg.params.2.1; omega)

theorem pulled {cfg : Config b j d t g} {a : Attempt b j}
    (fold : WhirCausalFold.Recovers cfg a.word a.alpha) (enough : Enough cfg a) :
    Pulled (cfg.src a.word) a.alpha a.target :=
  WhirOodBinding.pull cfg.cert cfg.limit cfg.half
    (cfg.params.2.1.trans (by decide)) cfg.params.1 (WhirFoldTransfer.recover_close (fold _ enough) enough) (fun _ _ => rfl)

variable (pr : Digest) [NeZero k] (pub : Public n m k) (z : Geometry g)
    (q fuel : ℕ) (init : Check (Parent × Wire k))

def Checks (c : Cache) (a : Parent) (p : Wire k) (o : Output k) (tr : Trace) (u : World) :=
  let cfg := aux pr pub z q
  ¬ WhirMultiProof.Collision c ∧
  WhirCausalOod.Checks q pub.ctx cfg c p.proof tr ∧
  WhirCausalMachine.Folds pr pub z q c a p o tr ∧
  Tested cfg.first.toConfig (a0 pr pub z q c a p o tr) u ∧
  Tested cfg.second.toConfig (a1 pr pub z q c p tr) u ∧
  Tested cfg.third.toConfig (a2 pr pub z q c p tr) u ∧
  let last := a3 pr pub u c p tr
  Pulled (cfg.last.src last.word) last.alpha last.target

theorem overhead :
    1 / (2 : ENNReal)^131 + (1 / 2^369 + (0 + 1 / 2^163)) ≤ 1 / 2^130 := by
  have mono (a b : ℕ) (h : a ≤ b) : 1 / (2 : ENNReal)^b ≤ 1 / 2^a :=
    ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) h) _
  have twice (a : ℕ) : 1 / (2 : ENNReal)^(a+1) + 1 / 2^(a+1) = 1 / 2^a := by
    rw [← ENNReal.add_div,ENNReal.div_eq_div_iff (by positivity) (by finiteness)
      (by positivity) (by finiteness),one_add_one_eq_two,← pow_succ,mul_one]
  rw [zero_add]
  refine (add_le_add le_rfl (add_le_add (mono 132 369 (by decide))
    (mono 132 163 (by decide)))).trans ?_
  exact le_of_eq (by rw [twice 131,twice 130])

/-- The cap applies separately to each request length and includes every PoW probe. -/
def Within (limit : ℕ) (u : World) :=
  ∀ t ∈ [106,78,47,34], WhirHonestRankedTrial.count (step k)
    (prog pr pub z q fuel init) q t u ≤ limit

theorem within_all (u : World) : Within pr pub z q fuel init q u :=
  fun _ _ => WhirHonestRankedTrial.count_le _ _ _ _ _

theorem detailed_ranked (limit : ℕ) (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ cost limit g ∧
      ∀ u ∉ exc, Within pr pub z q fuel init limit u → ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        Checks pr pub z q (final z pr pub q fuel init u) a p o tr u ∧
        let last := a3 pr pub u (final z pr pub q fuel init u) p tr
        valid (aux pr pub z q).last.w 6 34 g last u ∧ Enough (aux pr pub z q).last last := by
  let s := prog pr pub z q fuel init
  let cfg := aux pr pub z q
  obtain ⟨e0,b0,h0⟩ := ranked_bound (step k) s q limit cfg.first.toConfig (read0 pr pub z q fuel init)
  obtain ⟨e1,b1,h1⟩ := ranked_bound (step k) s q limit cfg.second.toConfig (read1 pr pub z q fuel init)
  obtain ⟨e2,b2,h2⟩ := ranked_bound (step k) s q limit cfg.third.toConfig (read2 pr pub z q fuel init)
  obtain ⟨e3,b3,h3⟩ := ranked_bound (step k) s q limit cfg.last (read3 pr pub z q fuel init)
  obtain ⟨e,se,he⟩ := WhirCausalMachine.machine pr pub z q fuel init hq
  let bad := {u | ¬ Ready pr pub z q fuel init u}
  let late := WhirSeedPrefix.bad (step k) s q 32
  have sl : law late ≤ 1 / 2^163 :=
    (WhirSeedPrefix.bound (step k) s q 32 le_rfl).trans (WhirSeedPrefix.full32 q hq)
  refine ⟨(e ∪ (bad ∪ (WhirTotalView.bad ∪ late))) ∪ ((e0 ∪ e1) ∪ (e2 ∪ e3)),
    (measure_union_le _ _).trans (add_le_add ?_ ?_),?_⟩
  · exact (measure_union_le _ _).trans ((add_le_add se ((measure_union_le _ _).trans
      (add_le_add (WhirCausalTrace.ready pr pub z q fuel init hq)
        ((measure_union_le _ _).trans (add_le_add WhirTotalView.null.le sl))))).trans overhead)
  · refine (measure_union_le _ _).trans ((add_le_add
      ((measure_union_le _ _).trans (add_le_add b0 b1))
      ((measure_union_le _ _).trans (add_le_add b2 b3))).trans ?_)
    rw [← mul_add,← mul_add,← mul_add]
    apply mul_le_mul_of_nonneg_left _ bot_le
    have combine (x y : ℚ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
        ENNReal.ofReal (x : ℝ) + ENNReal.ofReal (y : ℝ) = ENNReal.ofReal ((x+y : ℚ) : ℝ) := by
      rw [Rat.cast_add,ENNReal.ofReal_add (by exact_mod_cast hx) (by exact_mod_cast hy)]
    rw [combine _ _ (nonneg ..) (nonneg ..),combine _ _ (nonneg ..) (nonneg ..),
      combine _ _ (add_nonneg (nonneg ..) (nonneg ..)) (add_nonneg (nonneg ..) (nonneg ..))]
    exact le_rfl
  intro u out small a p o tr hit
  simp only [bad,Set.mem_ofPred_eq,Set.mem_union,not_or,not_not] at out
  obtain ⟨⟨outside,ready,good,safe⟩,⟨n0,n1⟩,n2,n3⟩ := out
  obtain ⟨c0,c1,c2,c3,ok⟩ := WhirTrialCoverage.machine pr pub z q fuel init hit ready good safe
  obtain ⟨ood,fold⟩ := he u outside a p o tr hit
  have enough := h3 u n3 (small 34 (by simp)) _ c3 ok
  exact ⟨⟨ready.2,ood,fold,h0 u n0 (small 106 (by simp)) _ c0,h1 u n1 (small 78 (by simp)) _ c1,h2 u n2 (small 47 (by simp)) _ c2,
    pulled fold.2.2.2 enough⟩,ok,enough⟩

theorem detailed (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ cost q g ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        Checks pr pub z q (final z pr pub q fuel init u) a p o tr u ∧
        let last := a3 pr pub u (final z pr pub q fuel init u) p tr
        valid (aux pr pub z q).last.w 6 34 g last u ∧ Enough (aux pr pub z q).last last := by
  obtain ⟨e,se,he⟩ := detailed_ranked pr pub z q fuel init q hq
  exact ⟨e,se,fun u out => he u out (within_all pr pub z q fuel init u)⟩

theorem machine (hq : q ≤ 2^46) :
    ∃ exc : Set World, law exc ≤ cost q g ∧
      ∀ u ∉ exc, ∀ a p o tr, Reached z pr pub q fuel init u a p o tr →
        Checks pr pub z q (final z pr pub q fuel init u) a p o tr u := by
  obtain ⟨e,se,he⟩ := detailed pr pub z q fuel init hq
  exact ⟨e,se,fun u hu a p o tr hit => (he u hu a p o tr hit).1⟩

end
end FormalProof4FHE.HasteBoots.WhirCausalQueries

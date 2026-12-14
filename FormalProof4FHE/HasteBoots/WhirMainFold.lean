module
public import FormalProof4FHE.HasteBoots.WhirOodBinding

@[expose] public section
namespace FormalProof4FHE.HasteBoots.WhirMainFold
open WhirGoldFour (K)
open WhirCandidateLedger (Slot)
open WhirFoldTransfer WhirCosetEvaluation WhirPriorScalars
open WhirOodBinding (Root Node Ticket source attempt BlockTrace NextCheck cap put row)
open WhirSharedSumcheck (Shift State)
open WhirClassicalRounds (Certificate)
open WhirJointQueries (Log)
open WhirCosetFold (Block)
open Finset MeasureTheory InputIndexedOracle NativeTranscript
open NativeRootMessage (Digest)
open scoped Classical
noncomputable section

variable {S R : Type} {b k d r t g : ℕ} {agr : ℚ}
    (profile : Digest) (plan : Fin r → Request)
    (step : S → OracleMachine.Command S R) (start : S) (q : ℕ)

/-- The main folds use larger domains than the auxiliary schedule. Keep
the exact charge for each width and share the adaptive query argument. -/
def foldCost (q b k : ℕ) :=
  rate q ((2^(b+k))^2*2^32-1) +
    ((q+1 : ℕ) : ENNReal) * ENNReal.ofReal ((3 / 2^132 : ℚ) : ℝ)

theorem wide (pick : Fin (q+1) → Log (S ⊕ R) → Attempt b k)
    (pos : 0 < b+k) (width : b+k ≤ 20)
    (c : Certificate (2^(b+k)) (2^(d+k)) agr)
    (price : WhirJointQueries.budget (2^(24-g)) t b ((c.A-1)/2^k) ≤ 3 / 2^132)
    (check : WhirOrdinary.Checked c)
    (read : Input → View r → Frame (2^b)) {w : K} (half : w^(2^(b+k-1)) = -1) :
    ∃ exc : Set World, law exc ≤ foldCost q b k ∧
    ∀ u ∉ exc, ∀ a : Attempt b k, covered step start q pick t a u →
      Draws profile plan read u (WhirSharedMachine.history step q start u).2 k
        (vertices (inverses w k) a.word) a.alpha →
      valid w d t g a u → close w d c.A a.word a.alpha a.target := by
  obtain ⟨e1,sz,good⟩ := WhirFoldTransfer.adaptive profile plan step start q read c check WhirGoldFour.two
    (by omega) pos half
  let bad := fun i => {u | ∀ᶠ m in Filter.atTop, u ∈ event step start q pick w d t g c.A i m}
  have bound (i) : law (bad i) ≤ ENNReal.ofReal ((3 / 2^132 : ℚ) : ℝ) :=
    (trial step start q pick w d t g c.A i (by omega)).trans
      (WhirRomSecurity.ofReal_rat_le_of_le price)
  refine ⟨e1 ∪ ⋃ i, bad i,(measure_union_le _ _).trans
    (add_le_add sz ((measure_iUnion_fintype_le law bad).trans ?_)),?_⟩
  · simpa [Finset.sum_const] using Finset.sum_le_sum (s := univ) (fun i _ => bound i)
  intro u out a sel draws ok
  apply good u (fun h => out (Or.inl h)) _ _ draws
  by_contra miss
  obtain ⟨i,free,atProbe⟩ := WhirFoldTransfer.first step start q t a u
  apply out
  refine Or.inr (Set.mem_iUnion.mpr ⟨i,?_⟩)
  filter_upwards [sel i free atProbe] with m eq
  simp only [event,Set.mem_ofPred_eq,eq]
  exact ⟨free,hit ok miss⟩

structure Edge (S R : Type) (q b k d t g : ℕ) where
  profile : Digest
  r : ℕ
  plan : Fin r → Request
  agr : ℚ
  pos : 0 < b+k
  width : b+k ≤ 20
  grind : g = 17 ∨ g = 18
  cert : Certificate (2^(b+k)) (2^(d+k)) agr
  price : WhirJointQueries.budget (2^(24-g)) t b ((cert.A-1)/2^k) ≤ 3 / 2^132
  check : WhirOrdinary.Checked cert
  limit : cert.B ≤ 21
  read : Input → View r → WhirFoldTransfer.Frame (2^b)
  w : K
  half : w^(2^(b+k-1)) = -1
  states : Slot → Input → View r → State K
  msg : Input → Fin 3 → K
  dst : Input → View r → Root d
  pick : Fin (q+1) → Log (S ⊕ R) → Ticket r b k
  shifts : Slot → Input → View r → Shift

def Edge.src {q : ℕ} (c : Edge S R q b k d t g) :=
  source c.cert c.limit c.half c.width c.pos

def Connects (c : Edge S R q b k d t g) (u : World) (x : Node (d+k)) (y : Node d) :=
  ∃ (a : Ticket c.r b k) (e : State K),
    x.root = c.src a.word ∧ y.root = c.dst a.pre a.view ∧
    BlockTrace step start q c.profile c.plan c.states c.msg u (c.src a.word) a.alpha x.state e ∧
    NextCheck step start q c.profile c.plan c.dst c.pick c.read c.shifts c.w t g u a e y.state

def cost (q b k d : ℕ) :=
  rate q (cap d) + (foldCost q b k +
    ((2^36 : ENNReal) * rate q 2 + (2^36 : ENNReal) * rate q 107))

theorem connect (c : Edge S R q b k d t g) :
    ∃ exc : Set World, law exc ≤ cost q b k d ∧
    ∀ u ∉ exc, ∀ x y, Connects step start q c u x y → y.ok → x.ok := by
  obtain ⟨a,sa,ha⟩ := WhirOodBinding.unique step start q c.profile c.plan c.dst
  obtain ⟨b',sb,hb⟩ := wide c.profile c.plan step start q
    (fun i h => attempt c.dst (c.pick i h)) c.pos c.width c.cert c.price c.check c.read c.half
  obtain ⟨f,sf,hf⟩ := WhirOodBinding.block_sound (d := d) (k := k)
    step start q c.profile c.plan c.states c.msg
  obtain ⟨j,sj,hj⟩ := WhirOodBinding.shift_sound step start q c.profile c.plan c.shifts
  refine ⟨a ∪ (b' ∪ (f ∪ j)),(measure_union_le _ _).trans (add_le_add sa
    ((measure_union_le _ _).trans (add_le_add sb ((measure_union_le _ _).trans
      (add_le_add sf sj))))),?_⟩
  rintro u out x y ⟨ticket,e,hx,hy,run,checked⟩ endOk
  simp only [Set.mem_union,not_or] at out
  obtain ⟨na,nb,nf,nj⟩ := out
  unfold Node.ok at endOk ⊢
  rw [hx]
  rw [hy] at endOk
  obtain ⟨i,near,ok⟩ := endOk
  obtain ⟨s,γ,receipt,tr,before,after⟩ := checked i near
  rw [← after] at ok
  obtain ⟨base,pts⟩ := hj u nj i s γ tr ok
  obtain ⟨ready,⟨post,done⟩,covered,draws,links⟩ := receipt
  obtain ⟨_,_,vars,size,⟨l,_,pt,claim⟩,_⟩ := id links
  have eq := WhirOodBinding.shift_eval size pts l
  rw [vars,pt,claim] at eq
  have sel := ha u na ticket.pre post ticket.z ticket.view ready done
    s.base.row (by rw [before]; exact near) ticket.y eq
  have same : ∀ j < 2^d, (attempt c.dst ticket).target j = s.base.row j := by
    simp only [attempt,sel]
    exact WhirOodBinding.represents_poly d s.base.row
  have ex := hb u nb (attempt c.dst ticket)
    (WhirOodBinding.coverage_target step start q c.dst c.pick covered) draws
    (WhirOodBinding.from_shift c.dst links pts same)
  have pulled := WhirOodBinding.pull c.cert c.limit c.half c.width c.pos ex same
  rw [before] at base pulled
  exact hf u nf _ _ _ _ _ run pulled base

structure Schedule (S R : Type) (q g : ℕ) where
  first : Edge S R q 19 1 17 106 g
  second : Edge S R q 15 4 13 106 g
  third : WhirOodBinding.Edge S R q 13 4 9 59 g
  last : WhirOodBinding.Config 12 3 6 39 g
  pick : Fin (q+1) → Log (S ⊕ R) → Attempt 12 3

def Chain (cfg : Schedule S R q g) (u : World) (x : Node 18) :=
  ∃ (y : Node 17) (z : Node 13) (l : Node 9),
    Connects step start q cfg.first u x y ∧
    Connects step start q cfg.second u y z ∧
    WhirOodBinding.Connects step start q cfg.third u z l ∧
    WhirOodBinding.Ends step start q cfg.pick cfg.last u l

def chainCost (q : ℕ) :=
  cost q 19 1 17 + (cost q 15 4 13 +
    (WhirOodBinding.transitionCost q + WhirOodBinding.finalCost q))

/-- All four main rounds use the same machine and oracle.
The intermediate nodes do not include a chosen polynomial. -/
theorem chain (cfg : Schedule S R q g) :
    ∃ exc : Set World, law exc ≤ chainCost q ∧
    ∀ u ∉ exc, ∀ x, Chain step start q cfg u x → x.ok := by
  obtain ⟨a,sa,ha⟩ := connect step start q cfg.first
  obtain ⟨b,sb,hb⟩ := connect step start q cfg.second
  obtain ⟨c,sc,hc⟩ := WhirOodBinding.connect step start q cfg.third (by decide)
  obtain ⟨f,sf,hf⟩ := WhirOodBinding.finish step start q cfg.pick cfg.last
  refine ⟨a ∪ (b ∪ (c ∪ f)),(measure_union_le _ _).trans (add_le_add sa
    ((measure_union_le _ _).trans (add_le_add sb ((measure_union_le _ _).trans
      (add_le_add sc sf))))),?_⟩
  rintro u out x ⟨y,z,l,xy,yz,zl,last⟩
  exact ha u (fun h => out (Or.inl h)) x y xy
    (hb u (fun h => out (Or.inr (Or.inl h))) y z yz
      (hc u (fun h => out (Or.inr (Or.inr (Or.inl h)))) z l zl
        (hf u (fun h => out (Or.inr (Or.inr (Or.inr h)))) l last)))

open WhirParameters (goldExt4Size)
theorem chain_numeric :
    chainCost q ≤ (q : ENNReal) * (1 / 2^166) + ((q+1 : ℕ) : ENNReal) * (7 / 2^131) := by
  have early : ENNReal.ofReal ((3 / 2^132 : ℚ) : ℝ) = 3 / 2^132 := by
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat]
  have term : ENNReal.ofReal ((1 / 2^130 : ℚ) : ℝ) = 1 / 2^130 := by
    push_cast
    rw [ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_one,
      ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_ofNat]
  have coeff : (1 / 2^170 : ENNReal) + 2 * (1 / 2^189 : ENNReal) +
      ((cap 17 : ENNReal) + cap 13 + (((2^(19+1))^2*2^32-1 : ℕ) : ENNReal) +
        (((2^(15+4))^2*2^32-1 : ℕ) : ENNReal) + 2^36 * (4 * 2 + 3 * 107)) /
        goldExt4Size ≤ (1 / 2^166 : ENNReal) := by
    have nz : 0 < goldExt4Size := by decide +kernel
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_div,
      ENNReal.toReal_pow,ENNReal.toReal_natCast,ENNReal.toReal_ofNat,ENNReal.toReal_one]
    norm_num [cap,goldExt4Size,WhirParameters.goldilocksPrime]
  have four : 2 * (3 / 2^132 : ENNReal) + 2 * (1 / 2^130) = 7 / 2^131 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num [ENNReal.toReal_mul,ENNReal.toReal_div]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left coeff (show (0:ENNReal) ≤ q from bot_le))
    (le_refl (((q+1 : ℕ) : ENNReal) * (7 / 2^131))))
  apply le_of_eq
  unfold chainCost cost foldCost WhirOodBinding.transitionCost WhirOodBinding.cost
    WhirOodBinding.finalCost WhirOodBinding.foldCost rate
  rw [term,early,← four]
  simp only [Nat.cast_ofNat,div_eq_mul_inv]
  ring

end
end FormalProof4FHE.HasteBoots.WhirMainFold

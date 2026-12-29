module
public import FormalProof4FHE.HasteBoots.HayateSecurity

@[expose] public section
/-!
# Replaying reached addresses with side information

An address is chosen using the leaf and other oracle domains.
The prover may see the entire oracle in superposition. The
analysis can reconstruct a statement, proof or extracted word
using the whole table. Fixation is needed only between admissible
runs at the same address with matching *outside* data, and only
for the current exceptional set. Distinct semantic descriptions
may share an address. We need no globally injective label encoder.
-/
namespace FormalProof4FHE.HasteBoots.HayateAddress

open Quantum
open HayateProfiles (Tape)
open HayateChecks (Test Safe Log)
open HayateScript (Script Runs)
open HayateVerifier (wide Format)
open HayateCosts (charge light)
open HayateFiatShamir (rate success conditioned covered)
open HayateReplay (scaled)
open HayateSecurity (Event)
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000
set_option exponentiation.threshold 1024

abbrev Leaf (W : QReg → Type) := Σ B, W B

structure Schedule (D : Type) (W : QReg → Type) (bs : List Bool) where
  domain : Fin bs.length → D → Prop
  pick : Fin bs.length → (D → Tape) → Leaf W → D
  inside : ∀ i f l, domain i (pick i f l)

variable {D A : Type} {W : QReg → Type} {bs : List Bool}

abbrev Program (D A : Type) (W : QReg → Type) (bs : List Bool) :=
  (D → Tape) → Leaf W → Script A bs

namespace Schedule
variable (s : Schedule D W bs) (v : Program D A W bs)

/-- No earlier query in this domain is needed to select the address. -/
def causal := ∀ i f g, (∀ z, ¬ s.domain i z → f z = g z) → s.pick i f = s.pick i g

def raw (f : D → Tape) (l : Leaf W) : List Tape :=
  List.ofFn fun i => f (s.pick i f l)

theorem length (f : D → Tape) (l : Leaf W) : (s.raw f l).length = bs.length :=
  List.length_ofFn

def output (f : D → Tape) (l : Leaf W) := (v f l).run (s.raw f l)

def test (i : Fin bs.length) (f : D → Tape) (l : Leaf W) :=
  (v f l).current ((s.raw f l).take i.val)

theorem prior_light (i : Fin bs.length) (narrow : i ∉ wide bs)
    (f : D → Tape) (l : Leaf W) : light (s.test v i f l).bad := by
  apply Script.current_light
  rw [List.length_take,s.length,min_eq_left i.isLt.le,List.getElem?_eq_getElem i.isLt]
  simp [wide] at narrow
  exact congrArg some narrow

def log (f : D → Tape) (l : Leaf W) : Log := fun y h =>
  ∃ i, y = f (s.pick i f l) ∧ h = (s.test v i f l).bad

theorem recorded (f : D → Tape) (l : Leaf W) :
    Runs (s.log v f l) (v f l) (s.output v f l) := by
  apply Runs.replay _ _ (s.length f l)
  intro i
  refine ⟨⟨i.val,(s.length f l) ▸ i.isLt⟩,?_,rfl⟩
  simp only [raw,List.getElem_ofFn]

variable (allowed : Event D W)

/-- Only the commitment and prefix information on a particular
    transcript has to identify the current test. -/
def resolved (f : D → Tape) (l : Leaf W) := ∀ (i : Fin bs.length) (g : D → Tape) (a : Leaf W),
  allowed g a → (∀ z, ¬ s.domain i z → f z = g z) → s.pick i f l = s.pick i g a →
    (s.test v i f l).bad = (s.test v i g a).bad

/-- An outside oracle plus the current address may determine the
    challenge condition through a public decoder. -/
theorem resolved_of_reader (read : Fin bs.length → (D → Tape) → D → Test)
    (stable : ∀ i f g, (∀ z, ¬ s.domain i z → f z = g z) → read i f = read i g)
    (explains : ∀ f l, allowed f l → ∀ i, (s.test v i f l).bad =
      (read i f (s.pick i f l)).bad) (f : D → Tape) (l : Leaf W) (ha : allowed f l) :
    s.resolved v allowed f l := by
  intro i g a hg same eq
  rw [explains f l ha,explains g a hg,stable i f g same,eq]

def possible (i : Fin bs.length) (f : D → Tape) (z : D) :=
  ∃ p : (D → Tape) × Leaf W, allowed p.1 p.2 ∧
    (∀ x, ¬ s.domain i x → f x = p.1 x) ∧ z = s.pick i p.1 p.2

def read (i : Fin bs.length) (f : D → Tape) (z : D) : Test :=
  if h : s.possible allowed i f z then s.test v i h.choose.1 h.choose.2 else .skip

theorem decoded (i : Fin bs.length) (f : D → Tape) (l : Leaf W)
    (ha : allowed f l) (ok : s.resolved v allowed f l) :
    (s.read v allowed i f (s.pick i f l)).bad = (s.test v i f l).bad := by
  have h : s.possible allowed i f (s.pick i f l) := ⟨(f,l),ha,fun _ _ => rfl,rfl⟩
  rw [read,dite_eq_left h]
  exact (ok i _ _ h.choose_spec.1 h.choose_spec.2.1 h.choose_spec.2.2).symm

/-- Erase the entire current domain before selecting a representative.
    This also makes the choice stable under resampling the domain. -/
def frozen (i : Fin bs.length) (f : D → Tape) :=
  HayateFiatShamir.refresh (s.domain i) f (fun _ => 0)

def bad (i : Fin bs.length) (f : D → Tape) (z : D) :=
  (s.read v allowed i (s.frozen i f) z).bad

theorem stable (i : Fin bs.length) (f g : D → Tape)
    (same : ∀ z, ¬ s.domain i z → f z = g z) : s.bad v allowed i f = s.bad v allowed i g := by
  have h : s.frozen i f = s.frozen i g := by
    funext z
    by_cases hz : s.domain i z
    · simp [frozen,HayateFiatShamir.refresh,hz]
    · simp [frozen,HayateFiatShamir.refresh,hz,same z hz]
  unfold bad
  rw [h]

theorem current (i : Fin bs.length) (f : D → Tape) (l : Leaf W)
    (ha : allowed f l) (ok : s.resolved v allowed f l) :
    s.bad v allowed i f (s.pick i f l) = (s.test v i f l).bad := by
  have base : ∀ x, ¬ s.domain i x → s.frozen i f x = f x :=
    HayateFiatShamir.outside _ _ _
  have h : s.possible allowed i (s.frozen i f) (s.pick i f l) := ⟨(f,l),ha,base,rfl⟩
  rw [bad,read,dite_eq_left h]
  exact (ok i _ _ h.choose_spec.1
    (fun x hx => (base x hx).symm.trans (h.choose_spec.2.1 x hx)) h.choose_spec.2.2).symm

theorem local_rate (i : Fin bs.length) (f : D → Tape) (z : D) :
    rate (s.bad v allowed i f) z ≤ charge (wide bs) i := by
  unfold charge
  split
  · exact (s.read v allowed i (s.frozen i f) z).small.trans (le_add_of_nonneg_left (by positivity))
  · rename_i narrow
    rw [add_zero]
    change light (s.read v allowed i (s.frozen i f) z).bad
    unfold read
    split
    · exact s.prior_light v i narrow _ _
    · change HayateTape.fraction (fun _ : Tape => False) ≤ 1 / (2:ℝ)^294
      simp only [HayateTape.fraction,rate,Finset.filter_false,Finset.card_empty,Nat.cast_zero,zero_div]
      positivity

theorem unscaled (prior : s.causal) [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q) :
    success I adv ρ (fun f l => allowed f l ∧ s.resolved v allowed f l ∧ ¬ Safe (s.log v f l)) ≤
      ENNReal.ofReal (∑ i, charge (wide bs) i) *
        ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  let hit := fun i f l => s.bad v allowed i f (s.pick i f l) (f (s.pick i f l))
  refine (covered I adv ρ _ hit ?_).trans ?_
  · rintro f l ⟨ha,ok,fail⟩
    by_contra! h
    apply fail
    rintro y b ⟨i,rfl,rfl⟩
    rw [← s.current v allowed i f l ha ok]
    exact h i
  · rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => show 0 ≤ charge (wide bs) i by
        unfold charge; split <;> positivity),Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact conditioned I adv ρ hq hQ _ (s.bad v allowed i) (s.pick i) (s.inside i)
      (prior i) (s.stable v allowed i)
      (by unfold charge; split <;> positivity) (by unfold charge; split <;> norm_num)
      (s.local_rate v allowed i)

theorem priced (prior : s.causal) [Fintype D] [DecidableEq D] {L : LocalSig} {B : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W B) (ρ : SubState B)
    {q Q bits : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64) (cap : Format.Cost bs bits) :
    success I adv ρ (fun f l => allowed f l ∧ s.resolved v allowed f l ∧ ¬ Safe (s.log v f l)) ≤
      ENNReal.ofReal (1/(2:ℝ)^bits) :=
  (s.unscaled v allowed prior I adv ρ hq hQ).trans (scaled qt qt' bits cap)

end Schedule
end
end FormalProof4FHE.HasteBoots.HayateAddress

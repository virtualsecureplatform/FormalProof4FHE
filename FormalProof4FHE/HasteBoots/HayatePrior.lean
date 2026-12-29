module
public import FormalProof4FHE.HasteBoots.HayatePartition
public import FormalProof4FHE.HasteBoots.HayateReplay

@[expose] public section
/-!
# A domain with one preceding read

A second verifier may start from a transcript computed with a
previous verifier's child oracle. A position of that child may
belong to the very same domain as the current position. At a
winning leaf it suffices that the current address can be replayed
using the outside oracle and at most one other point of the domain.
No choice of that point in advance and no extra adversary queries
are assumed. A repeated address has to be charged separately.
-/
namespace FormalProof4FHE.HasteBoots.HayatePrior

open HayateFiatShamir (success avg refresh outside rate conditioned)
open HayateReplay (success_mono)
open HayatePartition (Mask separate)
open Quantum MeasureTheory
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {X Y : Type} {W : QReg → Type}

abbrev Pick (X Y : Type) (W : QReg → Type) := (X → Y) → (Σ B, W B) → X

def supported (domain : X → Prop) (guess : Pick X Y W) (f : X → Y) (l : Σ B, W B) :=
  ∃ a : Option X, some (guess f l) ≠ a ∧ ∀ g : X → Y,
    (∀ z, ¬ domain z ∨ a = some z → f z = g z) → guess f l = guess g l

theorem direct (domain : X → Prop) (guess : Pick X Y W)
    (causal : ∀ f g, (∀ z, ¬ domain z → f z = g z) → guess f = guess g) :
    ∀ f l, supported domain guess f l := by
  intro f l
  exact ⟨none,by simp,fun g h => congrFun (causal f g (fun z hz => h z (Or.inl hz))) l⟩

def cut (domain : X → Prop) (m : Mask X) := fun x => domain x ∧ m (some x) = true

def shadow [Zero Y] (domain : X → Prop) (m : Mask X) (f : X → Y) : X → Y :=
  refresh (cut domain m) f (fun _ => 0)

theorem same [Zero Y] (domain : X → Prop) (m : Mask X) (f g : X → Y)
    (agree : ∀ z, ¬ cut domain m z → f z = g z) : shadow domain m f = shadow domain m g := by
  funext z
  by_cases h : cut domain m z
  · simp [shadow,refresh,h]
  simp [shadow,refresh,h,agree z h]

theorem replay [Zero Y] (domain : X → Prop) (guess : Pick X Y W)
    (f : X → Y) (l : Σ B, W B) (ok : supported domain guess f l)
    (inDom : domain (guess f l)) :
    ∃ a b : Option X, a ≠ b ∧ ∀ m : Mask X, m a = true → m b = false →
      cut domain m (guess f l) ∧ guess (shadow domain m f) l = guess f l := by
  obtain ⟨prev,ne,prior⟩ := ok
  refine ⟨_,prev,ne,fun m yes no => ⟨⟨inDom,yes⟩,(prior _ ?_).symm⟩⟩
  intro z hz
  refine (outside _ _ _ z ?_).symm
  rintro ⟨inc,mem⟩
  rcases hz with h|eq
  · exact h inc
  rw [← eq,no] at mem
  contradiction

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec X Y) W A) (ρ : SubState A)
    {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)

theorem empty (win : (X → Y) → (Σ B, W B) → Prop) (h : ∀ f l, ¬ win f l) :
    success I adv ρ win = 0 := by
  simp [success,avg,QuantumRuntime.evalDistMap_apply _ _ _ _ _ (MeasurableSet.singleton True),h]

include hq hQ

theorem restricted (domain : X → Prop) (bad : (X → Y) → X → Y → Prop)
    (guess : Pick X Y W)
    (causal : ∀ f g, (∀ x, ¬ domain x → f x = g x) → guess f = guess g)
    (stable : ∀ f g, (∀ x, ¬ domain x → f x = g x) → bad f = bad g)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hbad : ∀ f x, rate (bad f) x ≤ ε) :
    success I adv ρ (fun f l => domain (guess f l) ∧ bad f (guess f l) (f (guess f l))) ≤
      ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2) := by
  by_cases has : ∃ x, domain x
  · obtain ⟨x,hx⟩ := has
    let choose := fun f l => if domain (guess f l) then guess f l else x
    have inside : ∀ f l, domain (choose f l) := by
      intro f l
      unfold choose
      split <;> assumption
    have stable' : ∀ f g, (∀ z, ¬ domain z → f z = g z) → choose f = choose g := by
      intro f g eq
      unfold choose
      rw [causal f g eq]
    refine (success_mono I adv ρ _ _ ?_).trans
      (conditioned I adv ρ hq hQ domain bad choose inside stable' stable h0 h1 hbad)
    rintro f l ⟨ok,h⟩
    simpa only [choose,ite_eq_left ok] using h
  rw [empty I adv ρ _ (fun f l h => has ⟨_,h.1⟩)]
  exact bot_le

theorem find (domain : X → Prop) (bad : (X → Y) → X → Y → Prop)
    (guess : Pick X Y W) (win : (X → Y) → (Σ B, W B) → Prop)
    (cover : ∀ f l, win f l → domain (guess f l) ∧ supported domain guess f l ∧
      bad f (guess f l) (f (guess f l)))
    (stable : ∀ f g, (∀ x, ¬ domain x → f x = g x) → bad f = bad g)
    {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) (hbad : ∀ f x, rate (bad f) x ≤ ε) :
    success I adv ρ win ≤
      4 * (ENNReal.ofReal ε * ENNReal.ofReal ((1 + 2 * Real.sqrt ((q : ℝ) * Q)) ^ 2)) := by
  let choose := fun (m : Mask X) f => guess (shadow domain m f)
  let hit := fun m f l => cut domain m (choose m f l) ∧ bad f (choose m f l) (f (choose m f l))
  refine separate I adv ρ win hit ?_ ?_
  · intro f l hw
    obtain ⟨inc,ok,h⟩ := cover f l hw
    obtain ⟨a,b,ne,valid⟩ := replay domain guess f l ok inc
    refine ⟨a,b,ne,?_⟩
    intro m yes no
    obtain ⟨mem,eq⟩ := valid m yes no
    unfold hit choose
    rw [eq]
    exact ⟨mem,h⟩
  intro m
  exact restricted I adv ρ hq hQ (cut domain m) bad (choose m)
    (fun f g agree => congrArg guess (same domain m f g agree))
    (fun f g agree => stable f g (fun x hx => agree x (fun inCut => hx inCut.1)))
    h0 h1 hbad

end
end FormalProof4FHE.HasteBoots.HayatePrior

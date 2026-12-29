module
public import FormalProof4FHE.HasteBoots.HayateArgument
public import FormalProof4FHE.HasteBoots.HayateCircuit

@[expose] public section
/-!
# Quantum soundness of the registered HayateBoots relation

The event is false PBS evaluation or failure of canonical trace
extraction, including disagreement with a public handoff. The inputs,
handoffs and claims may be adaptive. Both roles use one adversary and one quantum
oracle. The checked event includes public registration and opening
correspondence. A separate transfer accounts for any gaps between
that event and an external verifier. No independence between these
events or between gates is used.
-/
namespace FormalProof4FHE.HasteBoots.HayateSecurity

open HayateNative
open HayateRole (Role calls)
open HayateProfiles (Tape)
open HayateCircuit (Claim Reading)
open HayateArgument (Channel)
open HayateVerifier (Format)
open HayateFiatShamir (success)
open HayateReplay (split_success success_mono)
open Quantum
open scoped Classical ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {D Z U P X Y : Type} {W : QReg → Type}
    {k r d g j n h : ℕ} {bs xs ys : List Bool}
    {v : P → Role r d g j n bs X Y xs ys} {goal : Claim k → Prop}

abbrev Event (D : Type) (W : QReg → Type) := (D → Tape) → (Σ B, W B) → Prop
abbrev Public (D : Type) (W : QReg → Type) (k : ℕ) :=
  (D → Tape) → (Σ B, W B) → Claim k
abbrev Check (D : Type) (W : QReg → Type) (k : ℕ) :=
  (D → Tape) → (Σ B, W B) → Claim k → Prop

def check (a : Channel D Z W v) (read : Reading v goal) : Check D W k := fun f l c =>
  let p := a.submit f l
  let z := a.format.result a.embed f p
  (v p).accepts z ∧ (v p).linked z ∧ read.registered p z.x c

def pair (main key : Check D W k) : Check D W k :=
  fun f l c => main f l c ∧ key f l c

def fails (c : Claim k) := ¬ c.correct ∨ ¬ c.extracted ∨ ¬ c.faithful

theorem no_failure (c : Claim k) (m : c.main) (s : c.key) : ¬ fails c := by
  have trace := c.faithful_of m s
  obtain ⟨hc,he⟩ := c.result trace
  rintro (bad|bad|bad)
  · exact bad hc
  · exact bad he
  exact bad trace

def batch16 (b : Batch) (main : Channel D Z W (fusedRole (g := g) b))
    (key : Channel D U W (keyRole (g := h) b)) : Check D W b.gates :=
  pair (check main (HayateCircuit.fused b)) (check key (HayateCircuit.switching b))

def batch17 (b : Batch) (main : Channel D Z W (prefixRole (g := g) b))
    (key : Channel D U W (keyRole (g := h) b)) : Check D W b.gates :=
  pair (check main (HayateCircuit.prefixLayout b)) (check key (HayateCircuit.switching b))

variable [Fintype D] [DecidableEq D] {L : LocalSig} {A : QReg}
    (I : L.Interp) (adv : QuantumComp L (qromBatchSpec D Tape) W A) (ρ : SubState A)

def Priced (a : Check D W k) (goal : Claim k → Prop) :=
  ∀ c : Public D W k, success I adv ρ (fun f l => a f l (c f l) ∧ ¬ goal (c f l)) ≤
    ENNReal.ofReal (1/(2:ℝ)^133)

def Sound (a : Check D W k) :=
  ∀ c : Public D W k, success I adv ρ (fun f l => a f l (c f l) ∧ fails (c f l)) ≤
    ENNReal.ofReal (1/(2:ℝ)^132)

theorem coupled {main key : Check D W k}
    (m : Priced I adv ρ main Claim.main) (s : Priced I adv ρ key Claim.key) :
    Sound I adv ρ (pair main key) := by
  intro c
  refine (split_success I adv ρ _
    (fun f l => main f l (c f l) ∧ ¬ (c f l).main)
    (fun f l => key f l (c f l) ∧ ¬ (c f l).key) ?_).trans
    ((add_le_add (m c) (s c)).trans ?_)
  · rintro f l ⟨⟨hm,hs⟩,bad⟩
    by_cases u : (c f l).main
    · right
      refine ⟨hs,fun w => ?_⟩
      exact no_failure (c f l) u w bad
    exact Or.inl ⟨hm,u⟩
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

section Run
variable {q Q : ℕ} (hq : adv.IsTotalQueryBound q) (hQ : adv.IsPointBound Q)
    (qt : q ≤ 2^64) (qt' : Q ≤ 2^64)
include hq hQ qt qt'

theorem role (a : Channel D Z W v) (read : Reading v goal)
    (cost : Format.Cost (calls j n d bs xs ys) 133) : Priced I adv ρ (check a read) goal := by
  intro c
  refine (success_mono I adv ρ _ a.missed ?_).trans (a.bound I adv ρ hq hQ qt qt' cost)
  rintro f l ⟨⟨pass,link,reg⟩,no⟩
  exact ⟨pass,link,fun valid => no (read.recover _ _ _ reg valid)⟩

theorem protocol16 (b : Batch) (main : Channel D Z W (fusedRole (g := g) b))
    (key : Channel D U W (keyRole (g := h) b)) : Sound I adv ρ (batch16 b main key) :=
  coupled I adv ρ (role I adv ρ hq hQ qt qt' main (HayateCircuit.fused b) (budget b).1)
    (role I adv ρ hq hQ qt qt' key (HayateCircuit.switching b) (budget b).2.2)

theorem protocol17 (b : Batch) (main : Channel D Z W (prefixRole (g := g) b))
    (key : Channel D U W (keyRole (g := h) b)) : Sound I adv ρ (batch17 b main key) :=
  coupled I adv ρ (role I adv ρ hq hQ qt qt' main (HayateCircuit.prefixLayout b) (budget b).2.1)
    (role I adv ρ hq hQ qt qt' key (HayateCircuit.switching b) (budget b).2.2)

end Run

def gap (accept : Event D W) (a : Check D W k) (c : Public D W k) : Event D W :=
  fun f l => accept f l ∧ ¬ a f l (c f l)

theorem transfer {a : Check D W k} (sound : Sound I adv ρ a)
    (accept : Event D W) (c : Public D W k) :
    success I adv ρ (fun f l => accept f l ∧ fails (c f l)) ≤
      success I adv ρ (gap accept a c) + ENNReal.ofReal (1/(2:ℝ)^132) := by
  refine (split_success I adv ρ _ (gap accept a c)
    (fun f l => a f l (c f l) ∧ fails (c f l)) ?_).trans (add_le_add le_rfl (sound c))
  rintro f l ⟨ha,fail⟩
  by_cases ok : a f l (c f l)
  · exact Or.inr ⟨ok,fail⟩
  exact Or.inl ⟨ha,ok⟩

theorem pq128 {a : Check D W k} (sound : Sound I adv ρ a)
    (accept : Event D W) (c : Public D W k)
    (bound : success I adv ρ (gap accept a c) ≤ ENNReal.ofReal (15/(2:ℝ)^132)) :
    success I adv ρ (fun f l => accept f l ∧ fails (c f l)) ≤
      ENNReal.ofReal (1/(2:ℝ)^128) := by
  refine (transfer I adv ρ sound accept c).trans ((add_le_add bound le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end
end FormalProof4FHE.HasteBoots.HayateSecurity

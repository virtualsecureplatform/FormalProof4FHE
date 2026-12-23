import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstFragileFixedSide

/-! # Polynomial advice about omitted controls with all exterior bits revealed -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent Tangent.Clique.Direct.Reorder.Block.Fixed
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Restriction
open Correction.Affine (Secret Body)
open Correction.Affine.Rigidity.Public (verify verified)
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)

variable (k : ℕ) (f : Guess k)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "PP" => publicSamples k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "fixedKey" => fixedRealView (p := publicSamples k) (native k) (fresh k)
variable {r : ℕ → ℕ} (e : LayoutAt r k)


local notation "I" => Fin (r k)
local notation "phaseAt" => Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.phase g PP
open FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled point_mix signed_prod SignedCost)

open Correction.Affine.Digits
open IntervalCover.Circuit.Gates.Decode (unpack queryPoly)
open Tangent.Clique.Direct.Flip.Original (size size_eq)
local notation "j₀" => Swap.first k

local notation "Idx" => Fin (prime k ^ 2)

theorem planted_union_list {α : Type} (A : α → View k → Prop) (L : Finset α) :
    plantedMass k (fun v ↦ ∃ l ∈ L, A l v) ≤ ∑ l ∈ L, plantedMass k (A l) := by
  induction L using Finset.induction_on with
  | empty =>
    simp [plantedMass,Fibers.conditioned,Fibers.above,Conditional.mean]
  | @insert l L hl ih =>
    rw [Finset.sum_insert hl]
    refine le_trans ?_ (add_le_add le_rfl ih)
    apply planted_union
    rintro v ⟨i,hi,hv⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact Or.inl hv
    exact Or.inr ⟨i,hi,hv⟩

structure Ticket where
  line : Fin (prime k ^ 2)
  target : OutsideBits k → Tag k
  reader : OutsideBits k → Reader k

def Allowed (w : Ticket k) (n : ℕ) : Prop :=
  ∀ b, BalancedTag (w.target b) ∧ Reads k (w.reader b) n

abbrev Tickets (m : ℕ) := Fin (m+1) → Ticket k

def ticketHit (w : Ticket k) := sideHit k w.line w.target w.reader

def listHit {m : ℕ} (W : Tickets k m) (v : View k) : Prop :=
  ∃ l, ticketHit k (W l) v

theorem worst_ticket {m : ℕ} (W : Tickets k m) :
    ∃ l, plantedMass k (listHit k W) ≤ ((m:ℝ)+1) * plantedMass k (ticketHit k (W l)) := by
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ
    (fun i ↦ plantedMass k (ticketHit k (W i))) Finset.univ_nonempty
  refine ⟨l,?_⟩
  have hh := planted_union_list k (fun i ↦ ticketHit k (W i)) Finset.univ
  simp only [Finset.mem_univ,true_and] at hh
  refine hh.trans ((Finset.sum_le_sum hl).trans ?_)
  simp

theorem list_hit_secure (hl : Hard depth) (B P : Polynomial ℕ)
    (W : ∀ j, Tickets j (P.eval j)) (hw : ∀ j i, Allowed j (W j i) (B.eval j)) :
    negligible (fun j ↦ ENNReal.ofReal (plantedMass j (listHit j (W j)))) := by
  choose l hm using fun j ↦ worst_ticket j (W j)
  have hh := side_secure hl B (fun j ↦ (W j (l j)).line)
    (fun j ↦ (W j (l j)).target) (fun j ↦ (W j (l j)).reader)
    (fun j b ↦ (hw j _ b).1) (fun j b ↦ (hw j _ b).2)
  refine negligible_of_le ?_ (scaled (P+1) hh)
  intro j
  apply ENNReal.ofReal_le_ofReal
  simp only [Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  exact hm j

def unpredicted {m : ℕ} (G : SignedSIS.Solver k) (W : Tickets k m) (v : View k) :=
  SignedSIS.Solves k v (G v) ∧ ¬listHit k W v

theorem split_tickets {m : ℕ} (G : SignedSIS.Solver k) (W : Tickets k m) :
    SignedSIS.success k G ≤ plantedMass k (unpredicted k G W) + plantedMass k (listHit k W) :=
  planted_union k (fun v ↦ SignedSIS.Solves k v (G v)) _ _ fun v h ↦
    (em (listHit k W v)).symm.imp_left (fun hn ↦ ⟨h,hn⟩)

theorem circular_iff_unpredicted (hl : Hard depth) :
    Circular ↔ ∀ (B : Polynomial ℕ) (G : ∀ j, SignedSIS.Solver j),
      (∀ j, SignedSIS.SmallSolver j (B.eval j) (G j)) →
      ∃ (Q P : Polynomial ℕ) (W : ∀ j, Tickets j (P.eval j)),
        (∀ j i, Allowed j (W j i) (Q.eval j)) ∧
        negligible (fun j ↦ ENNReal.ofReal (plantedMass j (unpredicted j (G j) (W j)))) := by
  rw [SignedSIS.circular_iff (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension depth_le hl)]
  constructor
  · intro hs B G hg
    let l (j : ℕ) : Fin (prime j ^ 2) := ⟨0,lt_of_le_of_lt (Nat.zero_le _) (prime_bounds j).1⟩
    refine ⟨0,0,fun j _ ↦ ⟨l j,fun _ ↦ initialTags j (l j),fun _ _ _ ↦ false⟩,
      fun j _ _ ↦ ⟨select_balanced (initial j),?_⟩,?_⟩
    · intro i
      rw [Polynomial.eval_zero]
      exact .constant _ _
    refine negligible_of_le ?_ (hs B G hg)
    intro j
    exact ENNReal.ofReal_le_ofReal (planted_mono j
      (B := fun v ↦ SignedSIS.Solves j v (G j v)) (fun _ h ↦ h.1))
  intro h B G hg
  obtain ⟨Q,P,W,hw,hn⟩ := h B G hg
  exact negligible_of_le (fun j ↦ ENNReal.ofReal_le_ofReal (split_tickets j _ _))
    (negligible_ofReal_add hn (list_hit_secure hl Q P W hw))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Fragile

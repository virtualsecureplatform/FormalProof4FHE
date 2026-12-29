import FormalProof4FHE.LWE.GSWOneCircularGroupUnionSecurity

/-! # Accepted input records and the cost of missing groups -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.GroupOmission
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit.Correction
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic
open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open PrecisionBudget (span)
open FreeSet (amount)
open GroupGraph (move Touches)
open GroupGraph (edges)
open GroupUnion (Cover)
open NativeHints (address)

/-! ## Reading pairs along an input-dependent path -/

section
variable (k : ℕ) {n : ℕ}
local notation "w" => width (FreeSet.index k)
local notation "W" => width k
local notation "I" => Fin (dimension k)
local notation "Level" => Fin (TFHE.Gadget.Base.Parameters.levels (native k))
local notation "Obs" => HelperEntropy.Observation k
local notation "All" => Fin n → Fin (2*(k+1)^4)
local notation "Grid" => Fin n × Fin (2*(k+1)^4) ↪ Fin (dimension k)
local notation "Links" => Finset (Fin n × Fin n)
local notation "SelectSet" => Fin (FreeSet.amount k) ↪ Fin n
local notation "Used" => Finset (Fin (dimension k) × Fin (dimension k))

/-- Responses may differ only in the retained band of unrecorded off-diagonal pairs. -/
def Agrees (T : Used) (X Z : Obs) :=
  X.1 = Z.1 ∧ ∀ c, X.2 c ≠ Z.2 c →
    ∃ (a b : I) (l : Level), a ≠ b ∧ (a,b) ∉ T ∧ W-w ≤ l.val ∧ address k c = some (a,b,l)

theorem reverse {T : Used} {X Z : Obs} (h : Agrees k T X Z) : Agrees k T Z X :=
  ⟨h.1.symm,fun c hc ↦ h.2 c hc.symm⟩

def Avoids (e : Grid) (x : All) (T : Used) (p : SelectSet) :=
  ∀ i j, i ≠ j → (e (p i,x (p i)),e (p j,x (p j))) ∉ T

noncomputable def changed (e : Grid) (x : All) (X : Obs) (G : Links) : Obs := X + (0,move k e x G)

theorem agree (e : Grid) (x : All) (X : Obs) (G : Links) {T : Used} {p : SelectSet}
    (h : Avoids k e x T p) :
    Agrees k T (changed k e x X G) (changed k e x X (G ∪ edges k p)) := by
  refine ⟨rfl,?_⟩
  intro c hc
  have hu : Touches k e x (edges k p) c := by
    by_contra hn
    exact hc (by simp only [changed,Prod.snd_add,Pi.add_apply,GroupGraph.outside k e x G _ c hn])
  obtain ⟨i,j,l,hi,hg,hl,ha⟩ := hu
  obtain ⟨⟨a,b⟩,_,he⟩ := Finset.mem_image.mp hg
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨_,_,_,e.injective.ne (fun he ↦ hi (congrArg Prod.fst he)),
    h a b (fun he ↦ hi (congrArg p he)),hl,ha⟩

def Tracks (e : Grid) (x : All) (f : Obs → ℝ) (r : Obs → Used) :=
  ∀ X, f X ≠ 0 → (∃ p, Avoids k e x (r X) p) ∧
    ∀ Z, Agrees k (r X) X Z → f Z = f X ∧ r Z = r X

noncomputable def choose [Nonempty (SelectSet)] (e : Grid) (x : All) (T : Used) : SelectSet :=
  if h : ∃ p, Avoids k e x T p then Classical.choose h else Classical.arbitrary _

theorem avoids [Nonempty (SelectSet)] {e : Grid} {x : All} {T : Used}
    (h : ∃ p, Avoids k e x T p) : Avoids k e x T (choose k e x T) := by
  rw [choose,dite_eq_left h]
  exact Classical.choose_spec h

noncomputable def part [Nonempty (SelectSet)] (e : Grid) (x : All)
    (f : Obs → ℝ) (r : Obs → Used) (p : SelectSet) (X : Obs) : ℝ :=
  if choose k e x (r X) = p then f X else 0

theorem restore [Nonempty (SelectSet)] (e : Grid) (x : All) (f : Obs → ℝ)
    (r : Obs → Used) (X : Obs) : (∑ p, part k e x f r p X) = f X := by
  simp [part]

theorem selected [Nonempty (SelectSet)] {e : Grid} {x : All} {f : Obs → ℝ}
    {r : Obs → Used} (h : Tracks k e x f r) {p : SelectSet} {X : Obs}
    (hp : part k e x f r p X ≠ 0) : f X ≠ 0 ∧ Avoids k e x (r X) p := by
  unfold part at hp
  by_cases he : choose k e x (r X) = p
  · rw [ite_eq_left he] at hp
    exact ⟨hp,he ▸ avoids k (h X hp).1⟩
  exact False.elim (hp (ite_eq_right he))

theorem preserve [Nonempty (SelectSet)] {e : Grid} {x : All} {f : Obs → ℝ}
    {r : Obs → Used} (h : Tracks k e x f r) (X : Obs) (G : Links) (p : SelectSet) :
    part k e x f r p (changed k e x X (G ∪ edges k p)) =
      part k e x f r p (changed k e x X G) := by
  by_cases hu : part k e x f r p (changed k e x X G) ≠ 0
  · obtain ⟨hf,hp⟩ := selected k h hu
    obtain ⟨he,hr⟩ := (h _ hf).2 _ (agree k e x X G hp)
    rw [part,he,hr]
    rfl
  by_cases hv : part k e x f r p (changed k e x X (G ∪ edges k p)) ≠ 0
  · obtain ⟨hf,hp⟩ := selected k h hv
    obtain ⟨he,hr⟩ := (h _ hf).2 _ (reverse k (agree k e x X G hp))
    unfold part
    rw [he,hr]
  exact (not_ne_iff.mp hv).trans (not_ne_iff.mp hu).symm

end

/-! ## Cost of all complete groups from one layout -/

section
variable (k : ℕ) {n : ℕ}
local notation "K" => (k+1)
local notation "m" => amount k
local notation "L" => span k
local notation "SelectSet" => Fin (FreeSet.amount k) ↪ Fin n

noncomputable def patterns (k n : ℕ) := Finset.univ.image
  (GroupGraph.edges k (n := n))

theorem mem (p : SelectSet) : edges k p ∈ patterns k n :=
  Finset.mem_image.mpr ⟨p,Finset.mem_univ _,rfl⟩

theorem many (hn : m ≤ n) : Nonempty (SelectSet) :=
  Function.Embedding.nonempty_of_card_le (by simpa)

theorem two (hk : FreeSet.Ready k) : 2 ≤ m :=
  le_trans (by decide : 2 ≤ 128*1^3) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hk.2.1 _))

theorem eligible (hk : FreeSet.Ready k) (hn : m ≤ n) :
    GroupUnion.Eligible k (patterns k n) := by
  obtain ⟨p⟩ := many k hn
  refine ⟨⟨_,mem k p⟩,?_,?_⟩
  · intro he
    obtain ⟨t,_,ht⟩ := Finset.mem_image.mp he
    have hu := two k hk
    have ha : (⟨0,by omega⟩ : Fin m) ≠ ⟨1,by omega⟩ :=
      fun h ↦ Nat.zero_ne_one (congrArg Fin.val h)
    exact Finset.notMem_empty _ (ht ▸ GroupGraph.edge k t ha)
  intro G hg
  obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hg
  exact ⟨t,Finset.Subset.refl _⟩

theorem price (hk : FreeSet.Ready k) (hn : m ≤ n) {c : ℕ} (hc : n^2 ≤ c*L) :
    Cover k (patterns k n) (K^(2*c)) := by
  refine GroupUnion.affordable k (eligible k hk hn) (.inr ?_)
  have hu : (GroupUnion.join (patterns k n)).card ≤ n^2 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,sq] using
      Finset.card_le_univ (GroupUnion.join (patterns k n))
  calc
    _ ≤ 4^(c*L) := (Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (hu.trans hc))
    _ = (2^L)^(2*c) := by rw [show 4 = 2^2 by decide,← pow_mul,← pow_mul,mul_left_comm]; ring
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self _ (Nat.succ_ne_zero k)) _

end

end FormalProof4FHE.LWE.GSWOneCircular.GroupOmission

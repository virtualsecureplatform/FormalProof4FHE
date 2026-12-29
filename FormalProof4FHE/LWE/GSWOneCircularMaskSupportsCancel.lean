import FormalProof4FHE.LWE.GSWOneCircularMaskCylindersSecurity

/-! # Cancellation by a missing or centered raw mask row -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.MaskSupports
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction GSWSampling Security RecursiveQuadraticParameters
open GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit hiding combine
open StoredParity.Circuit.Correction hiding fixed
open BoundedMoment StoredParity.Circuit GSWStoredSecurityView GSWMixedStoredView
open IntervalCover (noise)
open TFHE.NoiseBounds
open GSWQuadraticPreimageGSW
open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

open StoredParity.Circuit.Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled)
open IntervalDepth (observe)
open NativeParity (offset)
open GroupGraph (cell)
open PairDirections (line accept)

open CellBalance (Stable Matches)

open MaskCylinders (grid phase Change)

/-! ## A coordinate with zero mean on a whole fiber -/

section

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [Fintype C]

theorem vanish (p : A →+ B) [Fintype p.ker] [Nonempty C]
    (f : A → ℝ) (b : C → A) (hb : ∀ t, p (b t) = 0)
    (hz : ∀ x, (𝔼 t, f (x + b t)) = 0) (a : A) :
    (𝔼 r : p.ker, f (r.val+a)) = 0 := by
  have hc (t : C) : (𝔼 r : p.ker, f (r.val+a)) = 𝔼 r : p.ker, f (r.val+a+b t) := by
    symm
    let u : p.ker := ⟨b t,AddMonoidHom.mem_ker.mpr (hb t)⟩
    refine Fintype.expect_equiv (Equiv.addRight u) _ _ fun r ↦ ?_
    exact congrArg f (add_right_comm r.val a (b t))
  calc
    _ = 𝔼 t, 𝔼 r : p.ker, f (r.val+a+b t) := by
      simp only [← hc,Finset.expect_const Finset.univ_nonempty]
    _ = 0 := by
      rw [Finset.expect_comm]
      simp only [hz,Finset.expect_const Finset.univ_nonempty]

theorem split_sum {α : Type} (p : A →+ B) [Fintype p.ker] (a : A)
    (f : A → ℝ) (T : Finset α) (g : α → A → ℝ) {ε : ℝ}
    (hg : ∀ r, |f r - ∑ i ∈ T, g i r| ≤ ε)
    (hp : ∀ i ∈ T, (𝔼 r : p.ker, g i (r.val+a)) = 𝔼 r : p.ker, g i r.val) :
    |(𝔼 r : p.ker, f (r.val+a)) - 𝔼 r : p.ker, f r.val| ≤ 2*ε := by
  have hh : (𝔼 r : p.ker, ∑ i ∈ T, g i (r.val+a)) = 𝔼 r : p.ker, ∑ i ∈ T, g i r.val := by
    rw [Finset.expect_sum_comm,Finset.expect_sum_comm]
    exact Finset.sum_congr rfl hp
  rw [two_mul]
  refine (abs_sub_le _ (𝔼 r : p.ker, ∑ i ∈ T, g i (r.val+a)) _).trans (add_le_add ?_ ?_)
  · exact MaskCylinders.approximation fun r ↦ hg (r.val+a)
  rw [hh,abs_sub_comm]
  exact MaskCylinders.approximation fun r ↦ hg r.val

end

/-! ## Two ways a summand can cancel at the actual secret -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def Omit (f : V → ℝ) (i : I) := Function.Periodic f (Pi.single i (-1:R))

def Center (f : V → ℝ) (i : I) := ∀ z : V, (𝔼 c : R, f (z+(Pi.single i c : V))) = 0

def Skip (s : Ks) (f : V → ℝ) :=
  (∃ i, s i = true ∧ Omit k f i) ∨ ∃ i, s i = false ∧ Center k f i

def raw (u : Y) := grid k u 0 0

theorem raw_eq (u : Y) (z : V) : raw k u z = line k z 0 u := by
  simp [raw,grid]

theorem entry (s : Ks) (u : Y) (i : I) (c : R) :
    phase k s (raw k u) (Pi.single i c) = (-(binaryEmbed s i * c)) • u := by
  change offset s (raw k u _) = _
  rw [raw_eq,PairDirections.signal,dotProduct_single,zero_sub]

theorem one (s : Ks) (u : Y) (i : I) (hi : s i = true) :
    phase k s (raw k u) (Pi.single i (-1:R)) = u := by
  simp [entry,binaryEmbed,hi]

theorem none (s : Ks) (u : Y) (i : I) (hi : s i = false) (c : R) :
    phase k s (raw k u) (Pi.single i c) = 0 := by
  simp [entry,binaryEmbed,hi]

theorem cancel {s : Ks} {f : V → ℝ} {u : Y} (h : Skip k s f)
    (p : V →+ Y) [Fintype p.ker] (hp : p = phase k s (raw k u)) {a : V} (ha : p a = u) :
    (𝔼 r : p.ker, f (r.val+a)) = 𝔼 r : p.ker, f r.val := by
  rcases h with ⟨i,hi,hx⟩|⟨i,hi,hx⟩
  · exact MaskCylinders.term p a _ (ha.trans (by rw [hp]; exact (one k s u i hi).symm)) f hx
  have hb : ∀ c : R, p (Pi.single i c) = 0 := by rw [hp]; exact none k s u i hi
  rw [vanish p f _ hb hx a]
  simpa only [add_zero] using (vanish p f _ hb hx 0).symm

end

/-! ## A secret-dependent expansion on each raw mask grid -/

section

variable (k : ℕ)
local notation "R" => ZMod (modulus k)
local notation "Ks" => Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "µ" => noise k
local notation "Tr" => HelperEntropy.Observation k
local notation "Y" => Affine.Body k
local notation "I" => Fin (dimension k)
local notation "V" => Fin (dimension k) → ZMod (modulus k)

def Expansion (D : offer) (s : Ks) (u : Y) (ε : ℝ) :=
  ∀ X : Tr, ∃ (α : Type) (T : Finset α) (f : α → V → ℝ),
    (∀ z, |accept k D (X+raw k u z) - ∑ t ∈ T, f t z| ≤ ε) ∧
    ∀ t ∈ T, Skip k s (f t)

theorem stable {D : offer} {ε : ℝ} {s : Ks} {u : Y}
    (h : Expansion k D s u ε) {i : I} (hi : s i = true) : Stable k D s u (2*ε) := by
  let G := raw k u
  let p := phase k s G
  let a : V := Pi.single i (-1:R)
  have ha : p a = u := one k s u i hi
  have hx : ∀ r : p.ker, offset s (G (r.val+a)) = u := by
    intro r
    change p (r.val+a) = u
    rw [map_add,AddMonoidHom.mem_ker.mp r.property,zero_add,ha]
  have hy : ∀ r : p.ker, offset s (G r.val) = 0 :=
    fun r ↦ AddMonoidHom.mem_ker.mp r.property
  have hh : Matches k D (fun r : p.ker ↦ G (r.val+a)) (fun r : p.ker ↦ G r.val) (2*ε) := by
    intro X
    obtain ⟨α,T,f,hf,hs⟩ := h X
    exact split_sum p a (fun z ↦ accept k D (X+G z)) T f hf
      (fun t ht ↦ cancel k (hs t ht) p rfl ha)
  simpa only [sub_zero] using CellBalance.stable k hx hy hh

theorem unit (D : offer) (s : Ks) (u v : Y) :
    |observe k µ D s u - observe k µ D s v| ≤ 1 := by
  have ha : observe k µ D s u ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  have hb : observe k µ D s v ∈ Set.Icc (0:ℝ) 1 := VoteCurve.unit _
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hb.1).trans ha.2,(sub_le_self _ ha.1).trans hb.2⟩

theorem change {D : offer} {ε : ℝ} {i j : I} {c : Ks → ℝ}
    (hc : ∀ s, 0 ≤ c s) (he : (𝔼 s, c s) ≤ ε)
    (h : ∀ s : Ks, s i = true → s j = true → c s < 1 →
      Expansion k D s (cell k i j) (c s)) :
    Change k D {i,j} (cell k i j) (2*ε) := by
  intro v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
  rw [Finset.mul_expect]
  refine Finset.expect_le_expect fun s _ ↦ ?_
  unfold MaskCylinders.difference
  split
  · rename_i hs
    by_cases ht : c s < 1
    · have hi := hs i (by simp)
      exact stable k (h s hi (hs j (by simp)) ht) hi _
    exact (unit k _ _ _ _).trans (by linarith)
  · exact mul_nonneg (by norm_num) (hc s)

end

end FormalProof4FHE.LWE.GSWOneCircular.MaskSupports

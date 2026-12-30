import FormalProof4FHE.LWE.GSWOneCircularFixedInputsBound
import FormalProof4FHE.LWE.GSWOneCircularBlockLWEPad

/-! # Column counts and the exceptional probability for a binary secret -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.LiveColumns
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Finset
open GSWSelfKey Prediction
open FixedInputs (Flat pinned Saves)

section

variable {X Y : Type} {S T : Signals X} {m n : ℕ}
variable {l d w b : ℕ}
local notation "Address" => Option (Fin l × Fin m)

/-! ## The number of columns that need variable inputs -/

def ones (x : Bits l) := univ.filter fun i ↦ x i = true

/-- A column stays live when the test reads at least one bit in
every exterior position with coefficient one. -/
noncomputable def live (x : Bits l) (tag : (X → Bool) → Address)
    (V : Finset (X → Bool)) : Finset (Fin m) :=
  univ.filter fun j ↦ ∀ i ∈ ones x, some (i,j) ∈ V.image tag

theorem pivot (x : Bits l) (tag : (X → Bool) → Address) (V : Finset (X → Bool))
    {j : Fin m} (hj : j ∉ live x tag V) :
    ∃ i, x i = true ∧ ∀ f ∈ V, tag f ≠ some (i,j) := by
  simp only [live,mem_filter,mem_univ,true_and,not_forall] at hj
  obtain ⟨i,hi,hh⟩ := hj
  refine ⟨i,(mem_filter.mp hi).2,fun f hf h ↦ hh (mem_image.mpr ⟨f,hf,h⟩)⟩

theorem count (x : Bits l) (tag : (X → Bool) → Address) (V : Finset (X → Bool))
    (φ : Y → X) (hc : ∀ f ∈ V, ∀ i j, tag f = some (i,j) → Flat (f ∘ φ)) :
    (ones x).card * (live x tag V).card ≤ (pinned φ V).card := by
  rw [← card_product]
  refine le_trans ?_ (card_image_le (s := pinned φ V) (f := tag))
  apply card_le_card_of_injOn some
  · rintro ⟨i,j⟩ hi
    obtain ⟨hi,hj⟩ := mem_product.mp hi
    obtain ⟨f,hf,h⟩ := mem_image.mp ((mem_filter.mp hj).2 i hi)
    exact mem_image.mpr ⟨f,mem_filter.mpr ⟨hf,hc f hf i j h⟩,h⟩
  exact fun _ _ _ _ h ↦ Option.some.inj h

/-- When every live column accounts for at least 8w+5 fixed
inputs, their removal pays for the additions, the challenge gates
and the final output. If none remain, all wires are constant. -/
theorem compile {A : Signals Y} {f : X → Bool} (x : Bits l)
    (tag : (X → Bool) → Address) (V : Finset (X → Bool))
    (hv : (↑V : Signals X) ⊆ S) (hs : Saves V {f} (b+3))
    (hw : 8*w+5 ≤ (ones x).card) (φ : Y → X)
    (hc : ∀ g ∈ V, ∀ i j, tag g = some (i,j) → Flat (g ∘ φ))
    (ha : Builds A (pull φ S) ((live x tag V).card * (8*w)))
    (hz : live x tag V = ∅ → ∀ a b, φ a = φ b) :
    Builds A {f ∘ φ} b := by
  rcases (live x tag V).eq_empty_or_nonempty with he|he
  · exact FixedInputs.constant φ (hz he)
  refine FixedInputs.compile hs hv φ ha ?_
  have hh := (Nat.mul_le_mul_right _ hw).trans (count x tag V φ hc)
  rw [Nat.add_mul,mul_comm (8*w)] at hh
  have := card_pos.mpr he
  omega

/-- An upper bound on the number of live columns, independent of
the total sample count of the simulated GSW key. -/
theorem capacity {a t : ℕ} {f : X → Bool} (x : Bits l)
    (tag : (X → Bool) → Address) (V : Finset (X → Bool))
    (hs : Saves V {f} (b+3)) (hw : a ≤ (ones x).card)
    (ht : b+4 < a*(t+1)) : (live x tag V).card ≤ t := by
  let φ : Empty → X := Empty.elim
  have hp := count x tag V φ fun _ _ _ _ _ ↦ ⟨false,fun y ↦ y.elim⟩
  have hv := FixedInputs.size hs
  rw [card_singleton] at hv
  by_contra! h
  have := (Nat.mul_le_mul hw h).trans (hp.trans (card_filter_le _ _))
  change a*(t+1) ≤ V.card at this
  omega

/-! ## A finite tail bound for the number of true exterior bits -/

noncomputable def missing (T : Finset (Fin l)) (x : Bits l) : ℝ :=
  if ∀ i ∈ T, x i = false then 1 else 0

theorem chance (T : Finset (Fin l)) (ht : d ≤ T.card) :
    (𝔼 x : Bits l, missing T x) ≤ 1 / 2^d := by
  let e := Interaction.layout ht
  rw [BlockLWE.split e]
  refine expect_le univ_nonempty fun b _ ↦ ?_
  let G (a : Bits d) := if a = (fun _ ↦ false) then (1:ℝ) else 0
  have hg : (𝔼 a, G a) = 1 / 2^d := by
    rw [Fintype.expect_eq_sum_div_card]
    simp [G,Bits]
  rw [← hg]
  refine expect_le_expect fun a _ ↦ ?_
  unfold missing G
  split
  · rename_i h
    have he : a = (fun _ ↦ false) := by
      funext i
      have hi : e (.inl i) ∈ T := Interaction.inside_sub ht
        (((Interaction.inside ht).orderIsoOfFin (Interaction.inside_card ht)) i).property
      simpa [Restriction.join] using h _ hi
    simp [he]
  split <;> simp

noncomputable def rare (a : ℕ) (x : Bits l) : ℝ :=
  if (ones x).card < a then 1 else 0

/-- Split off a disjoint family of groups of exterior bits. Failure
to find one true bit in each group has a simple union bound. -/
theorem light {a : ℕ} (hl : a*d ≤ l) :
    (𝔼 x : Bits l, rare a x) ≤ (a:ℝ)/2^d := by
  let e : Fin a × Fin d ↪ Fin l := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hl)
  let F (i : Fin a) : Fin d ↪ Fin l :=
    ⟨fun j ↦ e (i,j),fun _ _ h ↦ (Prod.mk.inj (e.injective h)).2⟩
  let T (i : Fin a) := univ.map (F i)
  have ht (x : Bits l) : rare a x ≤ ∑ i, missing (T i) x := by
    have hp (i : Fin a) : 0 ≤ missing (T i) x := by unfold missing; split <;> simp
    by_cases h : ∃ i, ∀ j ∈ T i, x j = false
    · obtain ⟨i,hi⟩ := h
      refine le_trans ?_ (single_le_sum (f := fun i ↦ missing (T i) x) (fun i _ ↦ hp i) (mem_univ i))
      rw [missing,ite_eq_left hi]
      unfold rare
      split <;> simp
    push Not at h
    choose p hp' hx using h
    have ha : a ≤ (ones x).card := by
      rw [← Fintype.card_fin a,← card_univ]
      refine card_le_card_of_injOn p (fun i _ ↦ mem_filter.mpr ⟨mem_univ _,by simpa using hx i⟩) ?_
      intro i _ j _ hij
      obtain ⟨r,_,hr⟩ := mem_map.mp (hp' i)
      obtain ⟨s,_,hs⟩ := mem_map.mp (hp' j)
      exact (Prod.mk.inj (e.injective (show e (i,r) = e (j,s) from
        hr.trans (hij.trans hs.symm)))).1
    rw [rare,ite_eq_right (not_lt.mpr ha)]
    exact sum_nonneg fun i _ ↦ hp i
  refine (expect_le_expect (fun x _ ↦ ht x)).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum (fun i _ ↦ chance (T i) (d := d) (by simp [T]))).trans ?_
  simp [div_eq_mul_inv]

theorem average {a : ℕ} (hl : a*d ≤ l) (F : Bits l → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ x, |F x| ≤ 1)
    (hf : ∀ x, a ≤ (ones x).card → |F x| ≤ ε) :
    |𝔼 x, F x| ≤ ε + (a:ℝ)/2^d := by
  have hp (x : Bits l) : |F x| ≤ ε + rare a x := by
    unfold rare
    split
    · exact (hb x).trans (le_add_of_nonneg_left he)
    · rename_i h
      simpa only [add_zero] using hf x (not_lt.mp h)
  refine (abs_expect_le _ _).trans ((expect_le_expect (fun i _ ↦ hp i)).trans ?_)
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add le_rfl (light hl)

end

end FormalProof4FHE.LWE.GSWOneCircular.LiveColumns

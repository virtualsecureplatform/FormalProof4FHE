import FormalProof4FHE.LWE.GSWOneCircularDigitWindowComparison
import FormalProof4FHE.LWE.GSWOneCircularPolynomialBatchComparison
import FormalProof4FHE.LWE.GSWOneCircularNativeWordBatch

/-! # Polynomial restrictions on a choice of active rows at each digit -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.WindowBatch
open Finset

open MajorityBasis (Degree bits)
open MajorityAgreement (sign)
open MajorityPeak (Fits factor)
open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal
open GSWSelfKey Prediction
open Extrapolate (score)
open NativePublic (run)
open NativeParity (offset offset_run)
open MaskCharacter (mean rows column phase)
open DigitWindow (Supports back)
open PolynomialBatch (Reads observer field run_eq accept_eq)
open NativeWord (ones penalty penalty_le penalty_large)

/-! ## Testing just the selected rows at a single response digit -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "Pos" => Fin a
local notation "Secret" => Bits n
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a
local notation "Ix" => Fin t × Fin (2*m+1)

variable {w b L : ℕ}
local notation "B" => ZMod (2^(b+1))
local notation "Jset" => Set (Fin a)

def Local (s : Secret) (J : Jset) (w L b m t d : ℕ) (D : Raw → Bool) :=
  ∀ j ∈ J, ∀ h ∈ Ico L w, ∀ v : ZMod (2^(b+1)),
    ∃ e : (Fin t × Fin (2*m+1)) ↪ Fin n, (∀ i, s (e i) = true) ∧
      ∀ A : Mask, ∀ y : Body, Degree (bits m t) d
        (fun X ↦ field (D (A + column e j (back ((2:R)^(h-b)) v) X, y)))

theorem translate {s : Secret} {J : Jset} {D : Raw → Bool}
    (hd : Local s J w L b m t d D) (Z : Raw) :
    Local s J w L b m t d (fun X ↦ D (X+Z)) := by
  intro j hj h hh v
  obtain ⟨e,hs,he⟩ := hd j hj h hh v
  refine ⟨e,hs,fun A y ↦ ?_⟩
  obtain ⟨U,o⟩ := Z
  simp only [Prod.mk_add_mk,add_right_comm A _ U]
  exact he _ _

theorem local_of_rows (s : Secret) (J : Jset) (hs : t * (2*m+1) ≤ (ones s).card)
    {D : Raw → Bool} (hd : Reads d D) : Local s J w L b m t d D := by
  obtain ⟨p,hp⟩ := NativeWord.select s hs
  let f := (Fintype.equivFinOfCardEq (α := Ix) (show Fintype.card (Ix) = t*(2*m+1) by simp))
  let e := f.toEmbedding.trans p
  intro j _ h _ v
  exact ⟨e,fun i ↦ hp (f i),fun A y ↦ MaskCharacter.restrict e j _ A y hd⟩

theorem supports {s : Secret} {J : Jset} {D : Raw → Bool}
    (hd : Local s J w L b m t d D) (y : Body) (j : Pos) (hj : j ∈ J)
    (h : ℕ) (hh : h ∈ Ico L w) :
    Supports (phase s j) (MaskCharacter.fixed s j y (field ∘ D)) b m t d h := by
  choose e hs he using hd j hj h hh
  let z (v : B) := back ((2:R)^(h-b)) v
  refine ⟨fun v X ↦ Equiv.addRight (column (e v) j (z v) X),?_,?_⟩
  · intro v X A
    change phase s j (A + column (e v) j (z v) X) = phase s j A + _
    rw [phase,phase,vecMul_add,MaskCharacter.effect _ _ (hs v),Pi.add_apply,Pi.single_eq_same]
  intro v A c
  refine ⟨_,he v A (Function.update (binaryEmbed s ᵥ* A + y) j c),fun X ↦ ?_⟩
  change MaskCharacter.fixed s j y (field ∘ D) (A + column (e v) j (z v) X) c = _
  rw [MaskCharacter.fixed,MaskCharacter.freeze _ _ (hs v)]
  rfl

end

/-! ## Changing just the responses in the selected columns -/

section

structure Valid (q w L b m d : ℕ) : Prop where
  modulus : q = 2^w
  band : b ≤ L
  limit : L ≤ w
  length : 2*m+1 ≤ 2^b
  degree : Fits d m

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "Pos" => Fin a
local notation "Mask" => Matrix (Fin n) (Fin a) (ZMod q)
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a

variable {w b L : ℕ}

variable [NeZero q] {s : Bits n} {J : Set (Fin a)}
  {D : BatchTranscript (ZMod q) n a → Bool}
local notation "fee" => ((w:ℝ) * (2^(b+1) * factor ^ t))

theorem change_one (h : Valid q w L b m d) (hD : Local s J w L b m t d D)
    (j : Pos) (hj : j ∈ J) (v : Body) (z : R) :
    |mean s (v + Pi.single j (2^L*z)) (field ∘ D) - mean s v (field ∘ D)| ≤ 2 * fee := by
  have hb := DigitWindow.shift _ _ h.modulus h.band h.limit h.length h.degree
    (supports hD v j hj) z (v j)
  have he (A : Mask) : MaskCharacter.fixed s j v (field ∘ D) A (phase s j A + v j) =
      sign ((field ∘ D) (A,binaryEmbed s ᵥ* A + v)) := by
    simpa using MaskCharacter.insert s j v (field ∘ D) A 0
  simpa only [mean,MaskCharacter.insert,he] using hb

theorem change_all (h : Valid q w L b m d) (hD : Local s J w L b m t d D)
    (v z : Body) (hz : ∀ j ∉ J, z j = 0) :
    |mean s (v + (2:R)^L • z) (field ∘ D) - mean s v (field ∘ D)| ≤
      (a:ℝ) * (2 * fee) := by
  let P := field ∘ D
  let u := (2:R)^L • z
  let shift (i : ℕ) := (NativePublic.front i u : Raw).2
  have h₀ : shift 0 = 0 := by ext; simp [shift,NativePublic.front]
  have h₁ : shift a = u := by ext; simp [shift,NativePublic.front]
  let g (i : ℕ) := mean s (v + shift i) P
  have he := sum_range_sub g a
  rw [← Fin.sum_univ_eq_sum_range] at he
  change |mean s (v+u) P - mean s v P| ≤ _
  rw [← h₁,← show g 0 = mean s v P by simp [g,h₀]]
  change |g a - g 0| ≤ _
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  conv_rhs => lhs; rw [← Fintype.card_fin a]
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun j _ ↦ ?_
  have hj : shift (j.val+1) = shift j.val + Pi.single j (2^L*z j) := by
    have hh := NativePublic.front_succ (n := n) j u (u j)
    rw [Function.update_eq_self] at hh
    change (NativePublic.front _ u : Raw).2 = _
    rw [← hh]
    simp only [NativePublic.bump]
    exact add_comm _ _
  simp only [g,hj,← add_assoc]
  by_cases hy : j ∈ J
  · exact change_one h hD j hy _ _
  rw [hz j hy,mul_zero,Pi.single_zero,add_zero,sub_self,abs_zero]
  unfold factor
  positivity

theorem high (h : Valid q w L b m d) (hD : Local s J w L b m t d D)
    (χ : ProbComp R) (z : Body) (hz : ∀ j ∉ J, z j = 0) :
    |run χ s (0,(2:R)^L • z) (observer D) - run χ s 0 (observer D)| ≤ (a:ℝ)*fee := by
  rw [show (0:Raw) = (0,0) from rfl,run_eq,run_eq]
  refine NativeBias.iid_average _ _ _ fun v _ ↦ ?_
  rw [add_zero,accept_eq,accept_eq,← sub_div,sub_sub_sub_cancel_left,abs_div,abs_sub_comm,
    abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num)]
  convert change_all h hD v z hz using 1
  ring

end

end

/-! ## A displacement bound outside the selected columns -/

section
variable {n a m t d q : ℕ}
local notation "R" => ZMod q
local notation "Body" => Fin a → ZMod q
local notation "Raw" => BatchTranscript (ZMod q) n a

variable {w b L : ℕ}
local notation "Jset" => Set (Fin a)

variable [NeZero q] {s : Bits n} {J : Set (Fin a)}
  {D : BatchTranscript (ZMod q) n a → Bool}

variable (r l : ℕ)
local notation "µ" => UniformInterval.sample q r l

noncomputable def cost (a w L b t r l : ℕ) :=
  Reduction.loss a r l (2^L) + (a:ℝ)*w*(2^(b+1) * factor^t)

theorem cost_nonneg (a w L b t r l : ℕ) : 0 ≤ cost a w L b t r l := by
  unfold cost Reduction.loss factor
  positivity

def Near (J : Jset) (L : ℕ) (y : Body) :=
  ∀ j ∉ J, (LatticeCrypto.centeredRepr (y j)).natAbs ≤ 2^L

theorem split {y : Body} (hy : Near J L y) :
    ∃ z v : Body, y = (2:R)^L • z + v ∧
      (∀ j ∉ J, z j = 0) ∧ ∀ j, (LatticeCrypto.centeredRepr (v j)).natAbs ≤ 2^L := by
  obtain ⟨z,v,hv,hb⟩ := NativeMeasure.split_vector (2^L) ((2:ℤ)^L)
    (by positivity) (by simp) y
  simp only [Int.cast_pow,Int.cast_ofNat] at hv
  refine ⟨J.indicator z,fun j ↦ if j ∈ J then v j else y j,?_,
    fun _ hj ↦ Set.indicator_of_notMem hj _,?_⟩
  · funext j
    by_cases hj : j ∈ J
    · simpa [hj] using congrFun hv j
    simp [hj]
  intro j
  by_cases hj : j ∈ J
  · simpa only [hj,↓reduceIte] using hb j
  simpa only [hj,↓reduceIte] using hy j hj

theorem fixed (h : Valid q w L b m d) (hD : Local s J w L b m t d D)
    (Z : Raw) (hz : Near J L (offset s Z)) :
    |run µ s Z (observer D) - run µ s 0 (observer D)| ≤ cost a w L b t r l := by
  obtain ⟨z,v,hv,hj,hl⟩ := split hz
  have he : ((0,offset s Z) : Raw) = (0,v) + ((0,(2:R)^L • z) : Raw) := by
    rw [hv,Prod.mk_add_mk,zero_add,add_comm v]
  rw [offset_run µ s Z,he,cost,mul_assoc (a:ℝ)]
  exact (abs_sub_le _ _ _).trans (add_le_add
    (NativeMeasure.noise r l (2^L) s _ _ v hl) (high h hD µ z hj))

theorem pair (h : Valid q w L b m d) (hD : Local s J w L b m t d D)
    (Y Z : Raw) (hz : Near J L (offset s (Y-Z))) :
    |run µ s Y (observer D) - run µ s Z (observer D)| ≤ cost a w L b t r l := by
  simpa only [PolynomialBatch.observer,run,add_assoc,sub_add_cancel,add_zero] using
    fixed r l h (translate hD Z) _ hz

end

/-! ## Averaging over the active rows of a uniform key -/

section
variable {n a m t d q : ℕ}
local notation "Secret" => Bits n
local notation "Raw" => BatchTranscript (ZMod q) n a

variable {w b L : ℕ}
local notation "Jset" => Set (Fin a)

variable [NeZero q] {k : ℕ} (r l : ℕ)
local notation "µ" => UniformInterval.sample q r l

noncomputable def charge (a w L b t r l k : ℕ) :=
  cost a w L b t r l + (1/2:ℝ)^k

theorem charge_nonneg (a w L b t r l k : ℕ) : 0 ≤ charge a w L b t r l k :=
  add_nonneg (cost_nonneg _ _ _ _ _ _ _) (by positivity)

theorem average {u : ℕ} (hu : 3*(u+k) ≤ n) (f : Secret → ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (ht : ∀ s, f s ≤ 1)
    (hg : ∀ s, u ≤ (ones s).card → f s ≤ δ) :
    (𝔼 s, f s) ≤ δ + (1/2:ℝ)^k := by
  refine le_trans (b := 𝔼 s : Secret, (δ + penalty u s)) ?_ ?_
  · refine expect_le_expect fun s _ ↦ ?_
    by_cases h : u ≤ (ones s).card
    · exact (hg s h).trans (le_add_of_nonneg_right (by unfold NativeWord.penalty; positivity))
    exact (ht s).trans ((penalty_large s (le_of_not_ge h)).trans (le_add_of_nonneg_left hδ))
  rw [expect_add_distrib,expect_const univ_nonempty]
  exact add_le_add_right (penalty_le hu) _

theorem selected (h : Valid q w L b m d) (ht : 3*(t*(2*m+1)+k) ≤ n)
    (J : Secret → Jset) (Y Z : Secret → Raw) (D : Secret → Raw → Bool)
    (hD : ∀ s, t*(2*m+1) ≤ (ones s).card → Local s (J s) w L b m t d (D s))
    (hz : ∀ s, Near (J s) L (offset s (Y s-Z s))) :
    (𝔼 s, |run µ s (Y s) (observer (D s)) - run µ s (Z s) (observer (D s))|) ≤
      charge a w L b t r l k := by
  refine average ht _ (cost_nonneg _ _ _ _ _ _ _) ?_
    (fun s hs ↦ pair r l h (hD s hs) _ _ (hz s))
  intro s
  have h₀ := NativeParity.run_range µ s (Y s) (observer (D s))
  have h₁ := NativeParity.run_range µ s (Z s) (observer (D s))
  exact abs_sub_le_of_nonneg_of_le h₀.1 h₀.2 h₁.1 h₁.2

theorem between (h : Valid q w L b m d) (ht : 3*(t*(2*m+1)+k) ≤ n)
    (Y Z : Secret → Raw) (D : Secret → Raw → Bool) (hD : ∀ s, Reads d (D s)) :
    (𝔼 s, |run µ s (Y s) (observer (D s)) - run µ s (Z s) (observer (D s))|) ≤
      charge a w L b t r l k := by
  exact selected r l h ht (fun _ ↦ Set.univ) Y Z D
    (fun s hs ↦ local_of_rows s _ hs (hD s)) (fun _ _ hj ↦ (hj trivial).elim)

theorem uniform (h : Valid q w L b m d) (ht : 3*(t*(2*m+1)+k) ≤ n)
    (Z : Secret → Raw) (D : Secret → Raw → Bool) (hD : ∀ s, Reads d (D s)) :
    (𝔼 s, |run µ s (Z s) (observer (D s)) - score ($ᵗ Raw) (observer (D s))|) ≤
      charge a w L b t r l k := by
  have he (s : Secret) := NativePublic.all_random µ s (Z s) (observer (D s))
  simp only [← he]
  have hh (s : Secret) :
      |run µ s (Z s) (observer (D s)) -
        𝔼 v, run µ s ((0,v) + Z s) (observer (D s))| ≤
      𝔼 v, |run µ s (Z s) (observer (D s)) -
        run µ s ((0,v) + Z s) (observer (D s))| := by
    refine le_trans ?_ (abs_expect_le _ _)
    rw [expect_sub_distrib,expect_const univ_nonempty]
  refine (expect_le_expect fun s _ ↦ hh s).trans ?_
  rw [expect_comm]
  exact expect_le univ_nonempty fun v _ ↦
    between r l h ht Z (fun s ↦ (0,v)+Z s) D hD

end

end FormalProof4FHE.LWE.GSWOneCircular.WindowBatch

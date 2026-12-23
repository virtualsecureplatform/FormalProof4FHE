import FormalProof4FHE.LWE.GSWOneCircularSwitchDominance

/-! # Independent labels of secret blocks via synchronized affine cells -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Separate Separate.Cube Separate.Cube.Adaptive.Threshold

section Matching

variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype β] in
theorem rotate_fibers [DecidableEq α] (f : α → β) :
    ∃ π : Equiv.Perm α, (∀ x, f (π x) = f x) ∧
      (∀ x, π x = x → ∀ y, f x = f y → x = y) := by
  classical
  let S := Finset.univ.filter (fun π : Equiv.Perm α ↦ ∀ x, f (π x) = f x)
  let fix := fun π : Equiv.Perm α ↦ Finset.univ.filter fun x ↦ π x = x
  have hs : S.Nonempty := ⟨Equiv.refl _,by simp [S]⟩
  obtain ⟨π,hπ,hm⟩ := Finset.exists_min_image S (fun π ↦ (fix π).card) hs
  have hp := (Finset.mem_filter.mp hπ).2
  refine ⟨π,hp,?_⟩
  intro x xx y hxy
  have hx : x ∈ fix π := Finset.mem_filter.mpr ⟨Finset.mem_univ _,xx⟩
  have main : x = y := by
    by_contra h
    have yy : π y ≠ x := fun hy ↦ h (π.injective (xx.trans hy.symm))
    let σ := (Equiv.swap x y).trans π
    have hσ : σ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun z ↦ ?_⟩
      change f (π (Equiv.swap x y z)) = f z
      rw [hp]
      by_cases h₁ : z = x
      · simp [h₁,hxy]
      by_cases h₂ : z = y
      · simp [h₂,hxy]
      rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    have hlt : fix σ ⊂ fix π := by
      constructor
      · intro z hz
        have he := (Finset.mem_filter.mp hz).2
        change π (Equiv.swap x y z) = z at he
        by_cases h₁ : z = x
        · simp [h₁,yy] at he
        by_cases h₂ : z = y
        · simp [h₂,xx,h] at he
        rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂] at he
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
      intro hh
      have he := (Finset.mem_filter.mp (hh hx)).2
      simp [σ,yy] at he
    exact (Finset.card_lt_card hlt).not_ge (hm σ hσ)
  exact main

theorem match_labels [DecidableEq α] (f : α → β) :
    ∃ π : Equiv.Perm α, (∀ x, f (π x) = f x) ∧
      (Finset.univ.filter fun x ↦ π x = x).card ≤ Fintype.card β := by
  classical
  obtain ⟨π,hp,hf⟩ := rotate_fibers f
  refine ⟨π,hp,?_⟩
  have hi : Set.InjOn f (↑(Finset.univ.filter fun x ↦ π x = x)) := by
    intro x hx y _ hxy
    exact hf x (Finset.mem_filter.mp hx).2 y hxy
  exact (Finset.card_image_iff.mpr hi).symm.le.trans (Finset.card_le_univ _)

end Matching

variable {n d w q : ℕ} [NeZero q]
  (e : Fin d × Fin w ≃ Fin n)

def pack : (Fin d → Bits w) ≃ Bits n where
  toFun x j := x (e.symm j).1 (e.symm j).2
  invFun r i j := r (e (i,j))
  left_inv x := by funext i j; simp
  right_inv r := by funext j; simp

theorem layout (u : Fin d → Fin w) :
    ∃ E : Fin d ⊕ Fin (n-d) ≃ Fin n, ∀ i, E (.inl i) = e (i,u i) := by
  classical
  let f := fun i ↦ e (i,u i)
  have hi : Function.Injective f := fun _ _ h ↦ congrArg Prod.fst (e.injective h)
  let L := Equiv.ofInjective f hi
  have hc := Fintype.card_congr L
  have hh : Fintype.card (Fin (n-d)) = Fintype.card {j : Fin n // j ∉ Set.range f} := by
    rw [Fintype.card_subtype_compl,← hc]
    simp
  let E := (Equiv.sumCongr L (Fintype.equivOfCardEq hh)).trans (Equiv.sumCompl (· ∈ Set.range f))
  exact ⟨E,fun _ ↦ rfl⟩

def mix (x y : Fin d → Bits w) (s : Bits d) := fun i ↦ if s i then y i else x i

theorem coordinates (x y : Fin d → Bits w) (hd : ∀ i, x i ≠ y i) :
    ∃ (E : Fin d ⊕ Fin (n-d) ≃ Fin n) (ρ : Fin (n-d) → Option (Fin d))
      (b : Bits (n-d)) (z : Bits d), ∀ s,
      pack e (mix x y (Parity.combine z s)) = join E Bool (s,linked ρ b s) := by
  choose u hu using fun i ↦ Function.ne_iff.mp (hd i)
  obtain ⟨E,hE⟩ := layout e u
  let z := fun i ↦ x i (u i)
  let a := fun j ↦ e.symm (E (.inr j))
  let ρ := fun j ↦ if x (a j).1 (a j).2 = y (a j).1 (a j).2 then none else some (a j).1
  let b := fun j ↦ mix x y z (a j).1 (a j).2
  refine ⟨E,ρ,b,z,fun s ↦ ?_⟩
  funext j
  obtain ⟨i,rfl⟩ := E.surjective j
  cases i with
  | inl i =>
    simp only [join,pack,Equiv.coe_fn_mk,E.symm_apply_apply,Sum.elim_inl]
    rw [hE,e.symm_apply_apply]
    have h := hu i
    cases hx : x i (u i) <;> cases hy : y i (u i) <;> cases hs : s i <;>
      simp_all [z,mix,Parity.combine]
  | inr j =>
    change mix x y (Parity.combine z s) (a j).1 (a j).2 = _
    simp only [join,Equiv.coe_fn_mk,E.symm_apply_apply,Sum.elim_inr,linked,copy,ρ,b,mix,Parity.combine]
    have step (x y : Bool) (s : Bits d) (i : Fin d) (z : Bool) :
        (if z ^^ s i then y else x) = ((if z then y else x) ^^
          (if x = y then none else some i).elim false s) := by
      cases x <;> cases y <;> cases z <;> cases hs : s i <;> simp [hs]
    have he (a : Bool) (x y : Bits w) (v : Fin w) :
        (if a then y else x) v = (if a then y v else x v) := by cases a <;> rfl
    simp only [he]
    exact (he (z (a j).1 ^^ s (a j).1) (x (a j).1) (y (a j).1) (a j).2).trans
      (step _ _ s (a j).1 (z (a j).1))

variable {β : Type} (f : Fin d → Bits w → β)

def labels (r : Bits n) := fun i ↦ f i ((pack e).symm r i)

def selectBlock (π : Fin d → Equiv.Perm (Bits w)) (s : Bits d) :
    Equiv.Perm (Fin d → Bits w) :=
  Equiv.piCongrRight fun i ↦ if s i then π i else Equiv.refl _

theorem sampling (π : Fin d → Equiv.Perm (Bits w)) (G : Bits n → ℝ) :
    (𝔼 r, G r) = 𝔼 x : Fin d → Bits w, 𝔼 s, G (pack e (mix x (fun i ↦ π i (x i)) s)) := by
  rw [Finset.expect_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  refine (Finset.expect_congr rfl fun s _ ↦ ?_).trans (Fintype.expect_const _)
  refine Fintype.expect_equiv ((selectBlock π s).trans (pack e)) _ _ fun x ↦ ?_
  apply congrArg G
  rw [Equiv.trans_apply]
  apply congrArg (pack e)
  funext i
  cases hs : s i <;> simp [mix,selectBlock,hs]

theorem match_set (π : Fin d → Equiv.Perm (Bits w)) (hp : ∀ i x, f i (π i x) = f i x)
    (x : Fin d → Bits w) (s : Bits d) :
    labels e f (pack e (mix x (fun i ↦ π i (x i)) s)) = fun i ↦ f i (x i) := by
  funext i
  rw [labels,(pack e).symm_apply_apply]
  cases hs : s i <;> simp [mix,hs,hp]

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

theorem real_table (T : Raw) (r : Bits n) :
    Edges.affine g p χ D T r = sensitivity g p D (whole n) χ 0 T r := by
  rw [normalize]
  have ha (v : Fin (errorCount g n p) → ZMod q) :
      complete g p χ D r (v + reset g p r) =
      score (Twin.fixed χ (errorCount g n p) r) (onHalf g p D (whole n) (0,v)) := by
    unfold complete
    congr 1
    funext X
    simp only [onHalf,shifted,pad_id,reset]
    congr 2
    all_goals dsimp only
    all_goals abel
  rw [Edges.affine,Cube.response,ha,← zero_add (reset g p r),ha,sensitivity,pad_id,add_zero]
  rfl

theorem mixture {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (x y : Fin d → Bits w) (hd : ∀ i, x i ≠ y i) (T : Raw) :
    (𝔼 s, |Edges.affine g p χ D T (pack e (mix x y s))|) ≤ ε + ε := by
  obtain ⟨E,ρ,b,z,hz⟩ := coordinates e x y hd
  rw [← Fintype.expect_equiv (Parity.flipBy z)
    (fun s ↦ |Edges.affine g p χ D T (pack e (mix x y (Parity.combine z s)))|)
    (fun s ↦ |Edges.affine g p χ D T (pack e (mix x y s))|) (fun _ ↦ rfl)]
  simp_rw [hz,real_table]
  exact Sync.fixed g p E χ D ρ (hc E) 0 T b

open Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance

theorem absolute (T : Raw) (r : Bits n) : |Edges.affine g p χ D T r| ≤ 1 := by
  have hp (Y : ProbComp Bool) : (Pr[= true | Y]).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
  unfold Edges.affine Cube.response complete score
  rw [abs_sub_le_iff]
  exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
    (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩

variable [Fintype β]

theorem cell_bound {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (T : Bits n → Raw)
    (ht : ∀ x y : Fin d → Bits w, (∀ i, x i ≠ y i) → (∀ i, f i (y i) = f i (x i)) →
      ∃ U : Raw, ∀ s, let r := pack e (mix x y s)
                      phase g p (T r) r = phase g p U r) :
    (𝔼 r, |Edges.affine g p χ D (T r) r|) ≤
      ε + ε + d * ((Fintype.card β:ℝ) / 2^w) := by
  classical
  choose π hp hn using fun i ↦ match_labels (f i)
  let bad := fun (i : Fin d) (x : Bits w) ↦ if π i x = x then (1:ℝ) else 0
  have hb (i : Fin d) : (𝔼 x : Fin d → Bits w, bad i (x i)) ≤ (Fintype.card β:ℝ) / 2^w := by
    rw [marginal i (bad i),Fintype.expect_eq_sum_div_card]
    simp only [bad,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
    have hw : Fintype.card (Bits w) = 2^w := by simp [Bits]
    rw [hw,Nat.cast_pow,Nat.cast_ofNat]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (hn i)
  rw [sampling e π (fun r ↦ |Edges.affine g p χ D (T r) r|)]
  refine le_trans (b := 𝔼 x : Fin d → Bits w, (ε + ε + ∑ i, bad i (x i)))
    (Finset.expect_le_expect fun x _ ↦ ?_) ?_
  · by_cases hd : ∀ i, x i ≠ π i (x i)
    · obtain ⟨U,hU⟩ := ht x _ hd (fun i ↦ hp i (x i))
      simp only [Edges.affine,hU]
      exact (mixture e g p χ D hc x _ hd U).trans (le_add_of_nonneg_right
        (Finset.sum_nonneg fun i _ ↦ by unfold bad; split <;> norm_num))
    push Not at hd
    obtain ⟨i,hi⟩ := hd
    have hu : 1 ≤ ∑ j, bad j (x j) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ bad j (x j))
        (fun j _ ↦ by unfold bad; split <;> norm_num) (Finset.mem_univ i))
      simp [bad,hi.symm]
    refine le_trans (Finset.expect_le Finset.univ_nonempty fun _ _ ↦ absolute _ _ _ _ _ _) ?_
    linarith
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_sum_comm]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun i _ ↦ hb i).trans (by simp))

theorem label_bound {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (T : (Fin d → β) → Raw) :
    (𝔼 r, |Edges.affine g p χ D (T (labels e f r)) r|) ≤
      ε + ε + d * ((Fintype.card β:ℝ) / 2^w) := by
  refine cell_bound e f g p χ D he hc (fun r ↦ T (labels e f r)) ?_
  intro x y _ hy
  refine ⟨T (fun i ↦ f i (x i)),fun s ↦ ?_⟩
  have hv : labels e f (pack e (mix x y s)) = fun i ↦ f i (x i) := by
    funext i
    rw [labels,(pack e).symm_apply_apply]
    cases hs : s i <;> simp [mix,hs,hy]
  simp only [hv]

local notation "Body" => Fin (errorCount g n p) → ZMod q

def line (j : Fin n) (v u : Body) : Raw :=
  (Matrix.of fun i k ↦ if i = j then v k - u k else 0,v)

omit [NeZero q] in
theorem line_eval (j : Fin n) (v u : Body) (r : Bits n) :
    phase g p (line g p j v u) r = if r j then u else v := by
  funext k
  cases hj : r j <;> simp [phase,line,vecMul,dotProduct,binaryEmbed,hj]

omit [NeZero q] in
theorem interpolate (x y : Fin d → Bits w) (hd : ∀ i, x i ≠ y i)
    (F : Fin d → Bits w → Body) :
    ∃ U : Raw, ∀ s, phase g p U (pack e (mix x y s)) = ∑ i, F i (mix x y s i) := by
  choose u hu using fun i ↦ Function.ne_iff.mp (hd i)
  let A := fun i ↦ if x i (u i) then line g p (e (i,u i)) (F i (y i)) (F i (x i))
    else line g p (e (i,u i)) (F i (x i)) (F i (y i))
  refine ⟨∑ i, A i,fun s ↦ ?_⟩
  funext j
  obtain ⟨L,hl⟩ := Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.phase_linear
    g p (pack e (mix x y s)) j
  rw [← hl,map_sum,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hl]
  have h := hu i
  cases hx : x i (u i) <;> cases hy : y i (u i) <;> cases hs : s i <;>
    simp_all [A,line_eval,pack,mix]

def added (T : (Fin d → β) → Raw) (F : (Fin d → β) → Fin d → Bits w → Body)
    (r : Bits n) : Raw :=
  T (labels e f r) + (0,∑ i, F (labels e f r) i ((pack e).symm r i))

theorem additive {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (T : (Fin d → β) → Raw) (F : (Fin d → β) → Fin d → Bits w → Body) :
    (𝔼 r, |Edges.affine g p χ D (added e f g p T F r) r|) ≤
      ε + ε + d * ((Fintype.card β:ℝ) / 2^w) := by
  apply cell_bound e f g p χ D he hc
  intro x y hd hy
  let z := fun i ↦ f i (x i)
  obtain ⟨U,hU⟩ := interpolate e g p x y hd (F z)
  refine ⟨T z + U,fun s ↦ ?_⟩
  have hv : labels e f (pack e (mix x y s)) = z := by
    funext i
    rw [labels,(pack e).symm_apply_apply]
    cases hs : s i <;> simp [mix,hs,hy,z]
  have ha (r : Bits n) (a b : Raw) :
      phase g p (a+b) r = phase g p a r + phase g p b r := by
    simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  simp only [added,hv,(pack e).symm_apply_apply,ha,hU]
  simp [phase]

omit [Fintype β] in
def tangent (y : Fin n → ZMod q) : Raw :=
  (-(Layout.affine g n p + derivative g p y),-Layout.cross g n p y)

omit [Fintype β] in
theorem tangent_eq (y : Fin n → ZMod q) (r : Bits n) (v : Body) :
    Edges.affine g p χ D (tangent g p y + (0,v)) r =
      Cube.response g p χ D r (v - Layout.cross g n p (binaryEmbed r - y)) := by
  have hh := polar g p (binaryEmbed r - y) y
  rw [sub_add_cancel] at hh
  rw [Edges.affine,phase,tangent,reset]
  simp only [Prod.fst_add,Prod.snd_add,add_zero,vecMul_neg,vecMul_add,hh]
  congr 1
  abel

def component (y : Fin n → ZMod q) (i : Fin d) (u : Bits w) : Fin n → ZMod q :=
  fun j ↦ if (e.symm j).1 = i then binaryEmbed u (e.symm j).2 - y j else 0

omit [NeZero q] in
theorem component_eq (y : Fin n → ZMod q) (r : Bits n) (i : Fin d) (j : Fin n) :
    component e y i ((pack e).symm r i) j =
      if (e.symm j).1 = i then binaryEmbed r j - y j else 0 := by
  obtain ⟨⟨a,t⟩,rfl⟩ := e.surjective j
  by_cases h : a = i <;> simp [component,pack,binaryEmbed,h]

def withinBlock (Y : (Fin d → β) → Fin n → ZMod q)
    (z : Fin d → β) (i : Fin d) (u : Bits w) :=
  Layout.cross g n p (component e (Y z) i u)

open GSWStoredSecurityView GSWQuadraticPreimageGSW

def shift (y : Fin n → ZMod q) (r : Bits n) :=
  (∑ i, Layout.cross g n p (component e y i ((pack e).symm r i))) -
    Layout.cross g n p (binaryEmbed r - y)

theorem public_shift (y : Fin n → ZMod q) (r : Bits n) (j : Fin p) :
    shift e g p y r (Fin.castAdd (columns g n) j) = 0 := by
  unfold shift
  erw [Pi.sub_apply,Finset.sum_apply]
  simp [Layout.cross]

theorem pair (y : Fin n → ZMod q) (r : Bits n) (c : Fin (columns g n)) (j : Fin n)
    (h : (fullLayout g n).coordinate c = some j) :
    shift e g p y r (Fin.natAdd p c) =
      if (e.symm (encryptedIndex g c)).1 = (e.symm j).1 then 0 else
        -Layout.cross g n p (binaryEmbed r - y) (Fin.natAdd p c) := by
  unfold shift
  erw [Pi.sub_apply,Finset.sum_apply]
  by_cases hj : j = encryptedIndex g c
  · simp [Layout.cross,quadratic,h,hj,dotProduct,mulVec]
  rw [Finset.sum_eq_single (e.symm (encryptedIndex g c)).1]
  · split
    next he =>
      simp [Layout.cross,quadratic,h,hj,dotProduct,mulVec,mul_ite]
      simp [component_eq,he]
    next he =>
      simp [Layout.cross,quadratic,h,hj,dotProduct,mulVec,mul_ite]
      simp [component_eq,Ne.symm he]
  · intro i _ hi
    simp [Layout.cross,quadratic,h,hj,dotProduct,mulVec,mul_ite]
    simp [component_eq,Ne.symm hi]
  simp

noncomputable def difference (Y : (Fin d → β) → Fin n → ZMod q)
    (F : (Fin d → β) → Fin d → Bits w → Body) :=
  |𝔼 r, (Cube.response g p χ D r 0 - Cube.response g p χ D r
    ((∑ i, F (labels e f r) i ((pack e).symm r i)) -
      Layout.cross g n p (binaryEmbed r - Y (labels e f r))))|

theorem comparison {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (Y : (Fin d → β) → Fin n → ZMod q) (F : (Fin d → β) → Fin d → Bits w → Body) :
    |advantage g n p χ D - difference e f g p χ D Y F| ≤
      ε + ε + d * ((Fintype.card β:ℝ) / 2^w) := by
  rw [genuine_gap,difference,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [← tangent_eq]
  exact additive e f g p χ D he hc (fun u ↦ tangent g p (Y u)) F

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def length (k : ℕ) := 2*(k+1)^2

abbrev Grid (k : ℕ) := Fin (cubic k) × Fin (length k) ≃ Fin (dimension k)

noncomputable def grid (k : ℕ) : Grid k := Fintype.equivOfCardEq (by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,full_span]
  unfold length spanSize
  ring)

theorem penalty (k : ℕ) (B : ℕ) (hb : B * 2^k ≤ 2^length k) :
    (cubic k:ℝ) * ((B:ℝ) / 2^length k) ≤ (cubic k:ℝ) * (1/2)^k := by
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hb

theorem label_decay : negligible (fun k ↦ ENNReal.ofReal ((cubic k:ℝ) * (1/2)^k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible
    ((Polynomial.X+1)^3))
  intro k
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact le_rfl

variable {P : Polynomial ℕ} {B : ℕ → Type} [∀ k, Fintype (B k)]
  (D : ∀ k, ViewObserver k)
  (E : ∀ k, Grid k) (L : ∀ k, Fin (cubic k) → Bits (length k) → B k)
  (Y : ∀ k, (Fin (cubic k) → B k) → Fin (dimension k) → ZMod (modulus k))
  (F : ∀ k, (Fin (cubic k) → B k) → Fin (cubic k) → Bits (length k) →
    Fin (count k) → ZMod (modulus k))

noncomputable def target (k : ℕ) :=
  difference (E k) (L k) (native k) (publicSamples k) (fresh k) (D k) (Y k) (F k)

theorem uniform (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ δ : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (δ k)) ∧
      ∀ k (A : ViewObserver k), Within P k A → ∀ (e : Grid k)
        (β : Type) [Fintype β], Fintype.card β * 2^k ≤ 2^length k →
        ∀ (f : Fin (cubic k) → Bits (length k) → β)
          (T : (Fin (cubic k) → β) → Part k)
          (G : (Fin (cubic k) → β) → Fin (cubic k) → Bits (length k) →
            Fin (count k) → ZMod (modulus k)),
        (𝔼 r, |Edges.affine (native k) (publicSamples k) (fresh k) A
          (added e f (native k) (publicSamples k) T G r) r|) ≤ δ k := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hε hε) label_decay,?_⟩
  intro k A hA e β inst hb f T G
  have hc : ∀ u : LayoutAt cubic k, Controlled (native k) (publicSamples k) u
      (fresh k) A (ε k) := by
    intro u a t
    exact hu k _ hA u (fun _ ↦ a) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
  have he := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  exact (additive e f _ _ _ _ he hc T G).trans (add_le_add le_rfl (penalty k _ hb))

theorem approximation (hl : Hard cubic) (hd : Small D P)
    (hb : ∀ k, Fintype.card (B k) * 2^k ≤ 2^length k) :
    negligible (fun k ↦ ENNReal.ofReal
      |advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) - target D E L Y F k|) := by
  obtain ⟨δ,hδ,hu⟩ := uniform P hl
  refine negligible_of_le ?_ hδ
  intro k
  apply ENNReal.ofReal_le_ofReal
  rw [genuine_gap,target,difference,Finset.expect_sub_distrib]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [← tangent_eq]
  exact hu k _ (hd k) (E k) _ (hb k) (L k) (fun a ↦ tangent _ _ (Y k a)) (F k)

theorem circular_iff (hl : Hard cubic) (hd : Small D P)
    (hb : ∀ k, Fintype.card (B k) * 2^k ≤ 2^length k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (target D E L Y F k)) := by
  have h := approximation D E L Y F hl hd hb
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp
      ((le_abs_self _).trans (abs_sub_comm _ _).le))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add h hc)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add.mp (le_abs_self _))

theorem cross_only (hl : Hard cubic) (hd : Small D P)
    (hb : ∀ k, Fintype.card (B k) * 2^k ≤ 2^length k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |𝔼 r, (Cube.response (native k) (publicSamples k) (fresh k) (D k) r 0 -
        Cube.response (native k) (publicSamples k) (fresh k) (D k) r
          (shift (E k) (native k) (publicSamples k) (Y k (labels (E k) (L k) r)) r))|) :=
  circular_iff D E L Y
    (fun k ↦ withinBlock (E k) (native k) (publicSamples k) (Y k)) hl hd hb

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels

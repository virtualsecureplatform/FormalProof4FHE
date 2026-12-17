import FormalProof4FHE.LWE.GSWOneCircularSwitchLabels

/-! # Independent labels of secret blocks with adaptive selection inside each block -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Choice
open Restriction GSWSelfKey GSWSampling Prediction Extrapolate Interaction
open Separate Separate.Cube Separate.Cube.Adaptive.Threshold

open Separate.Cube.Adaptive.Threshold.Edges.Flux.Hadamard.Tagged.Reindexed.Dominance

variable {n d w m h q : ℕ} [NeZero q] {β : Type}
  (e : Fin d × Fin w ≃ Fin n) (a : Fin m × Fin h ≃ Fin w)
  (f : Fin d → Fin m → Bits h → β)
  (π : Fin d → Fin m → Equiv.Perm (Bits h))

abbrev Data (d w : ℕ) := Fin d → Bits w
abbrev Report (d m : ℕ) (β : Type) := Fin d → Fin m → β × Bool

def report (x : Data d w) : Report d m β := fun i j ↦
  let v := (pack a).symm (x i) j
  (f i j v, decide (π i j v ≠ v))

def valid (pick : Report d m β → Fin d → Fin m) :=
  ∀ (z : Report d m β) i, (∃ j, (z i j).2 = true) → (z i (pick z i)).2 = true

variable (pick : Report d m β → Fin d → Fin m)

def perm (i : Fin d) (j : Fin m) : Equiv.Perm (Bits w) :=
  (pack a).symm.trans ((Equiv.piCongrRight fun k ↦
    if k = j then π i k else Equiv.refl _).trans (pack a))

def partner (x : Data d w) : Data d w := fun i ↦
  perm a π i (pick (report a f π x) i) (x i)

local notation "Z" => report a f π
local notation "Y" => partner a f π pick

theorem at_slot (x : Data d w) (s : Bits d) (i : Fin d) (j : Fin m) :
    (pack a).symm (mix x (Y x) s i) j =
      if s i = true ∧ j = pick (Z x) i then π i j ((pack a).symm (x i) j)
      else (pack a).symm (x i) j := by
  cases hs : s i
  · simp [mix,hs]
  by_cases hj : j = pick (Z x) i <;> simp [mix,hs,partner,perm,Equiv.piCongrRight,hj]

theorem stable (hp : ∀ i j t, f i j (π i j t) = f i j t)
    (x : Data d w) (s : Bits d) :
    Z (mix x (Y x) s) = Z x := by
  funext i j
  unfold report
  rw [at_slot]
  split
  · simp [hp,(π i j).injective.eq_iff]
  rfl

theorem bijective (hp : ∀ i j t, f i j (π i j t) = f i j t) (s : Bits d) :
    Function.Bijective (fun x ↦ mix x (Y x) s) := by
  apply Finite.injective_iff_bijective.mp
  intro x y h
  have he : Z x = Z y := (stable a f π pick hp x s).symm.trans
    ((congrArg Z h).trans (stable a f π pick hp y s))
  funext i
  have hi := congrFun h i
  cases hs : s i <;> simp [mix,partner,he,hs] at hi <;> exact hi

theorem sampling (hp : ∀ i j t, f i j (π i j t) = f i j t)
    (G : Bits n → ℝ) :
    (𝔼 r, G r) = 𝔼 x : Data d w, 𝔼 s, G (pack e (mix x (Y x) s)) := by
  rw [Finset.expect_comm (s := Finset.univ) (t := Finset.univ)]
  symm
  refine (Finset.expect_congr rfl fun s _ ↦ ?_).trans (Fintype.expect_const _)
  let L := Equiv.ofBijective _ (bijective a f π pick hp s)
  exact Fintype.expect_equiv (L.trans (pack e)) _ _ fun _ ↦ rfl

def stalled (i : Fin d) (x : Bits w) :=
  ∀ j, π i j ((pack a).symm x j) = (pack a).symm x j

theorem distinct (hv : valid pick) (x : Data d w) (i : Fin d)
    (hi : ¬ stalled a π i (x i)) : x i ≠ Y x i := by
  unfold stalled at hi
  push Not at hi
  obtain ⟨j,hj⟩ := hi
  have ht := hv (Z x) i ⟨j,by simp [report,hj]⟩
  let t := pick (Z x) i
  have hm : π i t ((pack a).symm (x i) t) ≠ (pack a).symm (x i) t :=
    of_decide_eq_true ht
  intro he
  apply hm
  have hu := at_slot a f π pick x (fun _ ↦ true) i t
  rw [ite_eq_left ⟨rfl,rfl⟩] at hu
  simpa [mix,← he] using hu.symm

open scoped Classical in
theorem rare (i : Fin d) (hn : ∀ j,
    (Finset.univ.filter fun v ↦ π i j v = v).card * 2 ≤ 2^h) :
    (𝔼 x : Bits w, if stalled a π i x then (1:ℝ) else 0) ≤ (1/2)^m := by
  classical
  let S := Finset.univ.filter (stalled a π i)
  let T := fun j ↦ Finset.univ.filter (fun v ↦ π i j v = v)
  let F : S → ∀ j, ↥(T j) := fun x j ↦ ⟨(pack a).symm x.val j,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp x.property).2 j⟩⟩
  have hi : Function.Injective F := by
    intro x y he
    apply Subtype.ext
    apply (pack a).symm.injective
    exact funext fun j ↦ congrArg Subtype.val (congrFun he j)
  have ha : S.card * 2^m ≤ 2^w := by
    have hw : m * h = w := by simpa using Fintype.card_congr a
    have hc := Fintype.card_le_of_injective F hi
    simp only [Fintype.card_pi,Fintype.card_coe] at hc
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← hw,Nat.mul_comm m h,pow_mul]
    have ht := Finset.prod_le_prod (s := Finset.univ) (f := fun j ↦ (T j).card * 2)
      (g := fun _ ↦ 2^h) (fun j _ ↦ hn j)
    simpa [Finset.prod_mul_distrib] using ht
  rw [Fintype.expect_eq_sum_div_card,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hw : Fintype.card (Bits w) = 2^w := by simp [Bits]
  rw [hw,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul]
  exact_mod_cast ha

def secret (x : Data d w) (s : Bits d) := pack e (mix x (Y x) s)

variable (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "BlockE" => Fin d ⊕ Fin (n-d) ≃ Fin n

noncomputable def moved (x : Data d w) (s : Bits d) :=
  let r := secret e a f π pick x s
  Cube.response g p χ D r (shift e g p (binaryEmbed (pack e x)) r)

theorem on_cube {ε : ℝ} (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (x : Data d w) (hd : ∀ i, x i ≠ Y x i) :
    (𝔼 s, |moved e a f π pick g p χ D x s|) ≤ ε + ε := by
  let y : Fin n → ZMod q := binaryEmbed (pack e x)
  let F := fun i t ↦ Layout.cross g n p (component e y i t)
  obtain ⟨U,hU⟩ := interpolate e g p x (Y x) hd F
  let T := tangent g p y
  have ha (r : Bits n) (a b : Raw) :
      phase g p (a+b) r = phase g p a r + phase g p b r := by
    simp only [phase,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  have he (s : Bits d) : moved e a f π pick g p χ D x s =
      Edges.affine g p χ D (T + U) (pack e (mix x (Y x) s)) := by
    simp only [moved,secret,shift,(pack e).symm_apply_apply,← tangent_eq]
    unfold T y
    simp only [Edges.affine,ha,hU,F,y]
    simp [phase]
  simp_rw [he]
  exact mixture e g p χ D hc _ _ hd _

def sparse (π : Fin d → Fin m → Equiv.Perm (Bits h)) :=
  ∀ i j, (Finset.univ.filter fun v ↦ π i j v = v).card * 2 ≤ 2^h

theorem absolute_bound {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hn : sparse π) (hv : valid pick) :
    (𝔼 x, 𝔼 s, |moved e a f π pick g p χ D x s|) ≤ ε + ε + d * (1/2:ℝ)^m := by
  classical
  let bad := fun (i : Fin d) (x : Bits w) ↦ if stalled a π i x then (1:ℝ) else 0
  have hb (i : Fin d) : (𝔼 x : Data d w, bad i (x i)) ≤ (1/2:ℝ)^m := by
    rw [marginal i (bad i)]
    exact rare a π i (hn i)
  refine le_trans (b := 𝔼 x : Data d w, (ε + ε + ∑ i, bad i (x i)))
    (Finset.expect_le_expect fun x _ ↦ ?_) ?_
  · by_cases hh : ∀ i, ¬ stalled a π i (x i)
    · exact (on_cube e a f π pick g p χ D hc x
        (fun i ↦ distinct a f π pick hv x i (hh i))).trans (le_add_of_nonneg_right
          (Finset.sum_nonneg fun i _ ↦ by unfold bad; split <;> norm_num))
    push Not at hh
    obtain ⟨i,hi⟩ := hh
    have hu : 1 ≤ ∑ j, bad j (x j) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ bad j (x j))
        (fun j _ ↦ by unfold bad; split <;> norm_num) (Finset.mem_univ i))
      simp [bad,hi]
    refine le_trans (Finset.expect_le Finset.univ_nonempty (a := (1:ℝ)) fun s _ ↦ ?_) (by linarith)
    unfold moved Cube.response complete score
    have hp (X : ProbComp Bool) : (Pr[= true | X]).toReal ≤ 1 := by
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top probOutput_le_one
    dsimp only
    rw [abs_sub_le_iff]
    exact ⟨(sub_le_self _ ENNReal.toReal_nonneg).trans (hp _),
      (sub_le_self _ ENNReal.toReal_nonneg).trans (hp _)⟩
  rw [Finset.expect_add_distrib,Fintype.expect_const,Finset.expect_sum_comm]
  exact add_le_add le_rfl ((Finset.sum_le_sum fun i _ ↦ hb i).trans (by simp))

noncomputable def restoration :=
  |𝔼 x, 𝔼 s, (Cube.response g p χ D (secret e a f π pick x s) 0 -
    moved e a f π pick g p χ D x s)|

theorem comparison {ε : ℝ} (he : 0 ≤ ε) (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hp : ∀ i j t, f i j (π i j t) = f i j t) (hn : sparse π) (hv : valid pick) :
    |advantage g n p χ D - restoration e a f π pick g p χ D| ≤
      ε + ε + d * (1/2:ℝ)^m := by
  rw [genuine_gap,sampling e a f π pick hp (fun r ↦ Cube.response g p χ D r 0),restoration]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  simp only [secret,Finset.expect_sub_distrib,sub_sub_cancel]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans
    (absolute_bound e a f π pick g p χ D he hc hn hv)


theorem permutations [Fintype β] (hb : Fintype.card β * 2 ≤ 2^h) :
    ∃ σ : Fin d → Fin m → Equiv.Perm (Bits h),
      (∀ i j v, f i j (σ i j v) = f i j v) ∧ sparse σ := by
  choose σ hp hn using fun i j ↦ match_labels (f i j)
  exact ⟨σ,hp,fun i j ↦ (Nat.mul_le_mul_right 2 (hn i j)).trans hb⟩

theorem selector [NeZero m] : ∃ p : Report d m β → Fin d → Fin m, valid p := by
  classical
  let p := fun (z : Report d m β) (i : Fin d) ↦
    if h : ∃ j, (z i j).2 = true then Classical.choose h else (0 : Fin m)
  exact ⟨p,fun z i h ↦ by simp only [p,dite_eq_left h]; exact Classical.choose_spec h⟩

open GSWStoredSecurityView GSWQuadraticPreimageGSW

def pos (i : Fin d) (j : Fin m) (t : Fin h) := e (i,a (j,t))

def delta (x : Data d w) (s : Bits d) (v : Fin n) : ZMod q :=
  binaryEmbed (secret e a f π pick x s) v - binaryEmbed (pack e x) v

def pattern (x : Data d w) (s : Bits d) (u v : Fin n) : ZMod q :=
  if (e.symm u).1 = (e.symm v).1 then 0 else
    delta e a f π pick x s u * delta e a f π pick x s v

omit [NeZero q] in
theorem delta_pos (x : Data d w) (s : Bits d) (i : Fin d) (j : Fin m) (t : Fin h) :
    delta (q := q) e a f π pick x s (pos e a i j t) =
      binaryEmbed ((pack a).symm (mix x (Y x) s i) j) t -
        binaryEmbed ((pack a).symm (x i) j) t := by
  simp [delta,secret,pos,binaryEmbed,pack]
  rfl

theorem control (x : Data d w) (s : Bits d) (c : Fin (columns g n)) (j : Fin n)
    (hc : (fullLayout g n).coordinate c = some j) :
    shift e g p (binaryEmbed (pack e x)) (secret e a f π pick x s) (Fin.natAdd p c) =
      (fullLayout g n).weight c * pattern e a f π pick x s (encryptedIndex g c) j := by
  rw [Labels.pair _ _ _ _ _ _ _ hc,pattern]
  split
  · simp
  next he =>
    have hj : j ≠ encryptedIndex g c := by rintro rfl; exact he rfl
    simp [Layout.cross,quadratic,hc,hj,dotProduct,mulVec,mul_ite,delta]
    ring

theorem body (y : Fin n → ZMod q) (r : Bits n) (c : Fin (columns g n))
    (hc : (fullLayout g n).coordinate c = none) :
    shift e g p y r (Fin.natAdd p c) = 0 := by
  unfold shift
  erw [Pi.sub_apply,Finset.sum_apply]
  simp [Layout.cross,quadratic,hc,dotProduct,mulVec]

/-- Each slot retains every linear statistic determined by its label. -/
def retained (i : Fin d) (j : Fin m) (W : Fin h → ZMod q) :=
  ∀ u v : Bits h, f i j u = f i j v →
    ∑ t, W t * binaryEmbed u t = ∑ t, W t * binaryEmbed v t

omit [NeZero q] in
theorem cancel (hp : ∀ i j t, f i j (π i j t) = f i j t)
    (x : Data d w) (s : Bits d) (i : Fin d) (j : Fin m)
    (W : Fin h → ZMod q) (hw : retained f i j W) (u : Fin n) :
    ∑ t, W t * pattern e a f π pick x s u (pos e a i j t) = 0 := by
  have hz : ∑ t, W t * delta e a f π pick x s (pos e a i j t) = 0 := by
    simp_rw [delta_pos,mul_sub]
    rw [Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    apply hw
    rw [at_slot]
    split
    · exact hp _ _ _
    rfl
  by_cases hi : (e.symm u).1 = i
  · simp [pattern,pos,hi]
  simp only [pattern,pos,e.symm_apply_apply,hi,ite_false]
  simp_rw [mul_left_comm (W _) (delta (q := q) e a f π pick x s u)]
  rw [← Finset.mul_sum]
  unfold pos at hz
  rw [hz,mul_zero]

omit [NeZero q] in
theorem support (x : Data d w) (s : Bits d) (i : Fin d) (j : Fin m)
    (hij : j ≠ pick (Z x) i) (t : Fin h) (u : Fin n) :
    pattern (q := q) e a f π pick x s u (pos e a i j t) = 0 := by
  rw [pattern,delta_pos,at_slot]
  simp [hij]

/-- Offsets invisible to all slot statistics. The matrix is indexed by
secret coordinates before multiplication by the column gadget weight. -/
def invisible (b : Fin (errorCount g n p) → ZMod q) :=
  (∀ j : Fin p, b (Fin.castAdd (columns g n) j) = 0) ∧
  ∃ R : Fin n → Fin n → ZMod q,
    (∀ c, b (Fin.natAdd p c) = match (fullLayout g n).coordinate c with
      | none => 0
      | some j => (fullLayout g n).weight c * R (encryptedIndex g c) j) ∧
    (∀ u v, R u v = R v u) ∧
    (∀ u v, (e.symm u).1 = (e.symm v).1 → R u v = 0) ∧
    (∀ i j W, retained f i j W → ∀ u, ∑ t, W t * R u (pos e a i j t) = 0) ∧
    (∀ i, ∃ l, ∀ j, j ≠ l → ∀ t u, R u (pos e a i j t) = 0)

theorem hidden (hp : ∀ i j t, f i j (π i j t) = f i j t)
    (x : Data d w) (s : Bits d) :
    invisible e a f g p (shift e g p (binaryEmbed (pack e x)) (secret e a f π pick x s)) := by
  refine ⟨public_shift _ _ _ _ _, pattern e a f π pick x s, ?_, ?_, ?_,
    cancel e a f π pick hp x s, fun i ↦ ⟨_,support e a f π pick x s i⟩⟩
  · intro c
    cases hc : (fullLayout g n).coordinate c with
    | none => exact body _ _ _ _ _ _ hc
    | some j => exact control _ _ _ _ _ _ _ _ _ _ _ hc
  · intro u v
    simp only [pattern,eq_comm (a := (e.symm u).1),mul_comm (delta e a f π pick x s u)]
  · intro u v he
    simp [pattern,he]

def respects :=
  ∀ (b : Fin (errorCount g n p) → ZMod q), invisible e a f g p b →
    ∀ X : Raw, liftObserver g n p D (X.1,X.2+b) = liftObserver g n p D X

theorem bound [Fintype β] [NeZero m] {ε : ℝ} (he : 0 ≤ ε)
    (hc : ∀ E : BlockE, Controlled g p E χ D ε)
    (hb : Fintype.card β * 2 ≤ 2^h) (hd : respects e a f g p D) :
    advantage g n p χ D ≤ ε + ε + d * (1/2:ℝ)^m := by
  obtain ⟨σ,hp,hn⟩ := permutations f hb
  obtain ⟨J,hv⟩ := selector (d := d) (m := m) (β := β)
  have hz (x : Data d w) (s : Bits d) :
      Cube.response g p χ D (secret e a f σ J x s) 0 = moved e a f σ J g p χ D x s := by
    let r := secret e a f σ J x s
    have ht := hd _ (hidden e a f σ J g p hp x s)
    unfold moved Cube.response complete
    simp only [add_zero]
    congr 2
    funext X
    exact (ht (X.1,X.2 + vecMul (binaryEmbed r) (Layout.affine g n p) +
      Layout.cross g n p (binaryEmbed r))).symm
  rw [genuine_gap,sampling e a f σ J hp (fun r ↦ Cube.response g p χ D r 0)]
  unfold secret at hz
  simp only [hz]
  refine (Finset.abs_expect_le _ _).trans ?_
  exact (Finset.expect_le_expect fun _ _ ↦ Finset.abs_expect_le _ _).trans
    (absolute_bound e a f σ J g p χ D he hc hn hv)

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def slots (k : ℕ) : Fin (k+1) × Fin (2*(k+1)) ≃ Fin (length k) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin]
    unfold length
    ring)

variable {P : Polynomial ℕ} {M H : ℕ → ℕ} {B : ℕ → Type} [∀ k, Fintype (B k)]
  (D : ∀ k, ViewObserver k) (E : ∀ k, Grid k)
  (A : ∀ k, Fin (M k) × Fin (H k) ≃ Fin (length k))
  (L : ∀ k, Fin (cubic k) → Fin (M k) → Bits (H k) → B k)

/-- Security in the original stored game for observers invariant under
the sparse offsets annihilated by the specified linear statistics. -/
theorem security (hl : Hard cubic) (hd : Small D P)
    (hm : ∀ k, k+1 ≤ M k) (hb : ∀ k, Fintype.card (B k) * 2 ≤ 2^H k)
    (hr : ∀ k, respects (E k) (A k) (L k) (native k) (publicSamples k) (D k)) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) := by
  obtain ⟨ε,hε,hu⟩ := uniform_menu P 1 hl
  refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hε hε) label_decay)
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hc : ∀ u : LayoutAt cubic k, Controlled (native k) (publicSamples k) u
      (fresh k) (D k) (ε k) := by
    intro u x t
    exact hu k _ (hd k) u (fun _ ↦ x) (fun _ ↦ t) (fun _ ↦ ⟨0,by simp⟩)
  have he := (Finset.expect_nonneg fun _ _ ↦ abs_nonneg _).trans
    (hc (Prefix.splitAt (Block.fits k)) 0 0)
  have : NeZero (M k) := ⟨by have := hm k; omega⟩
  refine (bound (E k) (A k) (L k) _ _ _ _ he hc (hb k) (hr k)).trans ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_succ_le (hm k)))
    (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Sync.Labels.Choice

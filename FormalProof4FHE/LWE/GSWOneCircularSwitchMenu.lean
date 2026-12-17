import FormalProof4FHE.LWE.GSWOneCircularSwitchOptimal

/-! # Secret-selected references for the retained subset comparison -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu
open GSWQuadraticPreimageGSW GSWGadget Restriction GSWSelfKey GSWSampling Prediction Extrapolate Recycle TFHE.NoiseBounds

section Finite
variable {q n d : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (e f : Fin d ⊕ Fin (n-d) ≃ Fin n) (a R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "Half" => BatchTranscript (ZMod q) d M
local notation "Tri" => BatchTranscript (ZMod q) d N
local notation "C" => Core.compiler e a g p
local notation "Wide" => UniformInterval.sample q R rounds

variable {l : ℕ} (tables : Fin l → BatchTranscript (ZMod q) d (d.choose 2)) (pick : Bits d → Fin l) (D : Observer g n p)

theorem reference_score (z : Raw) :
    score (reference g p e a R rounds (fun s ↦ tables (pick s))) (onHalf g p D e z) =
      𝔼 s, conditionalScore g p Wide D e z s (phase g p (liftPhase g p e a (tables (pick s))) s) := by
  unfold conditionalScore score reference
  rw [bind_assoc,BlockBinary.probOutput_bind_uniform_fintype_toReal,Fintype.expect_eq_sum_div_card]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [Reduction.draw,Reduction.emit,Twin.fixed,bind_assoc,pure_bind,zero_add]
  have he (U : Masks q d M) (y v : Fin M → ZMod q) :
      (U,vecMul (binaryEmbed s) U + v + y) =
        (U,vecMul (binaryEmbed s) U + y) + ((0,v) : Half) :=
    Prod.ext (add_zero _).symm (add_right_comm _ _ _)
  simp only [he,onHalf,Fixed.shifted,pad_sum]
  simp only [add_assoc]

set_option maxHeartbeats 600000 in
theorem bound (T : ProbComp Tri) (hm : 0 < M) {δ ε : ℝ}
    (h : tvDist (T >>= generate C R rounds) (reference g p e a R rounds (fun s ↦ tables (pick s))) ≤ δ)
    (hc : ∀ (z : Raw) (t : Fin l → Half),
      (𝔼 s, |sensitivity g p D e Wide z (t (pick s)) s|) ≤ ε) :
    2 * (M:ℝ) * gain g p D e f a R rounds T ≤ (δ + ε) + (δ + ε) := by
  let H := 𝔼 b, 𝔼 B, 𝔼 s, score (Twin.fixed Wide M s) (onHalf g p D e (exterior g p e b B))
  have ht (t : ℕ) : |stageAt g p D e f a R rounds T t - H| ≤ δ + ε := by
    unfold stageAt H
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun b _ ↦ ?_)
    rw [← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun B _ ↦ ?_)
    refine (abs_sub_le _ (score (reference g p e a R rounds (fun s ↦ tables (pick s)))
      (onHalf g p D e (offsetAt g p e f b B t))) _).trans (add_le_add ?_ ?_)
    · exact (abs_probOutput_toReal_sub_le_tvDist _ _).trans ((tvDist_bind_right_le _ _ _).trans h)
    rw [reference_score,← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans ?_
    let v : Fin M → ZMod q := fun i ↦ if i.val < t then adjustment g p e f b i else 0
    have ha := hc (exterior g p e b B) (fun i ↦ liftPhase g p e a (tables i) + (0,v))
    simp only [conditionalScore,affine_score]
    simp only [offsetAt,addBody,← add_assoc,← pad_sum]
    exact ha
  rw [telescope _ _ _ _ _ _ _ _ _ hm]
  exact (abs_sub_le _ H _).trans (add_le_add (ht 0) ((abs_sub_comm _ _).le.trans (ht M)))

end Finite

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem security (N : Polynomial ℕ) {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {h : ℕ → ℕ} (hh : Slack h)
    (H : ∀ k, Signal k) (hH : ∀ᶠ k in Filter.atTop, ∃ (Z : Fin (N.eval k) → Source k) (pick : Bits (cubic k) → Fin (N.eval k)),
      Fits k (h k) (H k) (fun s ↦ Z (pick s))) :
    negligible (fun k ↦ ENNReal.ofReal (measured k (D k) (source (H k) (narrow k)))) := by
  obtain ⟨ε,hε,hc⟩ := uniform_menu P N hl
  have hn := negligible_ofReal_add (negligible_error hh) hε
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add hn hn)
  filter_upwards [Filter.eventually_ge_atTop 7,hh.1,hH] with k hk hs hz
  obtain ⟨Z,pick,hz⟩ := hz
  apply ENNReal.ofReal_le_ofReal
  have hm : 0 < count k := by unfold count errorCount publicSamples; omega
  have hp : 1 ≤ 2 * (count k:ℝ) := by
    have : 1 ≤ (count k:ℝ) := by exact_mod_cast hm
    linarith
  have hn' : 0 ≤ measured k (D k) (source (H k) (narrow k)) := abs_nonneg _
  refine (le_mul_of_one_le_left hn' hp).trans ?_
  apply bound _ _ _ _ _ _ _ Z pick _ _ hm (distance hk hs hz)
  intro x u
  exact hc k _ (hd k) (left k) (fun _ ↦ x) u pick

def touches {d : ℕ} (S : Finset (Fin d)) (c : Triangle.Index d) : Prop :=
  ∃ i j : Fin d, ∃ h : i < j, Triangle.rank i j h = c ∧ (i ∈ S ∨ j ∈ S)

open scoped Classical in
noncomputable def mixed (k h : ℕ) (S : Finset (Fin (cubic k))) : Signal k :=
  fun s c ↦ if touches S c then genuineSignal k s c else Triangle.signal (exponent k h + 2) s c

theorem local_fit (k h l : ℕ) (S : Finset (Fin (cubic k))) (hk : 7 ≤ k) (hl : 2^S.card ≤ l) :
    ∃ (Z : Fin l → Source k) (pick : Bits (cubic k) → Fin l),
      Fits k h (mixed k h S) (fun s ↦ Z (pick s)) ∧
      ∀ s t, (∀ i ∈ S, s i = t i) → pick s = pick t := by
  classical
  have hn : Fintype.card (S → Bool) ≤ Fintype.card (Fin l) := by
    simpa [Fintype.card_fun] using hl
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le hn
  let pick := fun s : Bits (cubic k) ↦ enc (fun i ↦ s i)
  let guess := fun x : Fin l ↦ Function.invFun enc x
  have hg (s : Bits (cubic k)) (i : S) : guess (pick s) i = s i := by
    simp [guess,pick,Function.leftInverse_invFun enc.injective _]
  let q := modulus k
  let d := cubic k
  have localFit (c : Triangle.Index d) :
      ∃ (A : Fin l → Vec q d) (b : ZMod q), ∀ s : Bits d,
        (LatticeCrypto.centeredRepr (mixed k h S s c -
          (b - dotProduct (binaryEmbed s) (A (pick s))))).natAbs ≤ 2^exponent k h := by
    by_cases ht : touches S c
    · obtain ⟨i,j,hij,he,hm⟩ := ht
      have hh (s : Bits d) : mixed k h S s c =
          -((2:ZMod q)^cutoff k * binaryEmbed s i * binaryEmbed s j) := by
        rw [mixed,ite_eq_left (show touches S c from ⟨i,j,hij,he,hm⟩),genuineSignal,← he,
          Triangle.signal_rank]
      have hz : (LatticeCrypto.centeredRepr (0:ZMod q)).natAbs ≤ 2^exponent k h := by
        simpa using (centeredRepr_natCast_natAbs_le (q := q) 0).trans (Nat.zero_le (2^exponent k h))
      rcases hm with hi | hj
      · refine ⟨fun x a ↦ if a = j then 2^cutoff k *
            (if guess x ⟨i,hi⟩ then 1 else 0) else 0,0,fun s ↦ ?_⟩
        rw [hh]
        convert hz using 3
        simp [dotProduct,mul_ite,hg,binaryEmbed]
        split_ifs <;> simp
      · refine ⟨fun x a ↦ if a = i then 2^cutoff k *
            (if guess x ⟨j,hj⟩ then 1 else 0) else 0,0,fun s ↦ ?_⟩
        rw [hh]
        convert hz using 3
        simp [dotProduct,mul_ite,hg,binaryEmbed]
    obtain ⟨Z,hZ⟩ := Optimal.upper (q := q) (d := d) (exponent k h)
    refine ⟨fun _ i ↦ Z.1 i c,Z.2 c,fun s ↦ ?_⟩
    rw [mixed,ite_eq_right ht]
    exact hZ s c
  choose A b ha using localFit
  refine ⟨fun x ↦ (Matrix.of fun i c ↦ A c x i,b),pick,⟨fun s c ↦ ?_,fun s c ↦ ha c s⟩,?_⟩
  case refine_2 =>
    intro s t he
    exact congrArg enc (funext fun i ↦ he i i.property)
  rw [mixed]
  split
  · exact magnitude k _ s c
  refine (magnitude k _ s c).trans (Nat.pow_le_pow_right (by decide) ?_)
  have ht : 8 ≤ scale k := by unfold scale; omega
  have : 4 * scale k ≤ scale k ^ 2 := by nlinarith
  unfold exponent cutoff
  omega

theorem fit (k h l : ℕ) (S : Finset (Fin (cubic k))) (hk : 7 ≤ k) (hl : 2^S.card ≤ l) :
    ∃ (Z : Fin l → Source k) (pick : Bits (cubic k) → Fin l),
      Fits k h (mixed k h S) (fun s ↦ Z (pick s)) := by
  obtain ⟨Z,pick,hZ,_⟩ := local_fit k h l S hk hl
  exact ⟨Z,pick,hZ⟩

theorem stars (N : Polynomial ℕ) {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {h : ℕ → ℕ} (hh : Slack h)
    (S : ∀ k, Finset (Fin (cubic k))) (hs : ∀ᶠ k in Filter.atTop, 2^(S k).card ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (measured k (D k) (source (mixed k (h k) (S k)) (narrow k)))) := by
  refine security N hl D hd hh _ ?_
  filter_upwards [Filter.eventually_ge_atTop 7,hs] with k hk hk'
  exact fit k _ _ _ hk hk'

noncomputable def signed (k : ℕ) (D : ViewObserver k) (H : Signal k) :=
  let G := gap (native k) (publicSamples k) D (left k) (cutoff k) (wideRadius k)
    (retries k) (source H (narrow k))
  let z := offsetAt (native k) (publicSamples k) (left k) (right k)
  𝔼 j : Fin (count k), 𝔼 b, 𝔼 B, (G (z b B j.val) j - G (z b B (j.val+1)) j) / 2

variable (k h : ℕ) (S : Finset (Fin (cubic k)))
local notation "E" => Triangle.Index (cubic k)

noncomputable def path (t : ℕ) : Signal k :=
  fun s c ↦ if c.val < t then genuineSignal k s c else mixed k h S s c

noncomputable def update (c : E) : Signal k :=
  fun s ↦ Function.update (path k h S c.val s) c (genuineSignal k s c)

theorem single (c : E) : path k h S (c.val+1) = update k h S c := by
  funext s i
  by_cases hi : i = c
  · subst i
    simp [update,path]
  rw [update,Function.update_of_ne hi]
  have hn : i.val ≠ c.val := fun e ↦ hi (Fin.ext e)
  simp only [path,show i.val < c.val + 1 ↔ i.val < c.val by omega]

noncomputable def step (D : ViewObserver k) (c : E) :=
  signed k D (update k h S c) - signed k D (path k h S c.val)

/-- The coupled table inputs differ by a known body offset on the 11 face only. -/
theorem coupled (i j : Fin (cubic k)) (hij : i < j)
    (ht : ¬ touches S (Triangle.rank i j hij)) (s : Bits (cubic k))
    (A : Table (Vec (modulus k) (cubic k)) ((cubic k).choose 2))
    (r : Vec (modulus k) ((cubic k).choose 2)) :
    let c := Triangle.rank i j hij
    let w : ZMod (modulus k) := 2^(exponent k h + 2) - 2^cutoff k
    encode (binaryEmbed s) A (r + update k h S c s) =
      encode (binaryEmbed s) A (r + path k h S c.val s) +
        (0,fun a ↦ if a = c ∧ s i = true ∧ s j = true then w else 0) := by
  intro c w
  refine Prod.ext (add_zero _).symm ?_
  funext a
  simp only [encode,Recycle.batch,Prod.snd_add,Pi.add_apply]
  by_cases ha : a = c
  · subst a
    simp only [update,Function.update_self,path,lt_self_iff_false,↓reduceIte,
      mixed,ite_eq_right ht,genuineSignal,c,Triangle.signal_rank,w]
    cases hi : s i <;> cases hj : s j <;> simp [binaryEmbed,hi,hj]
    ring
  simp [update,ha]

theorem inactive (D : ViewObserver k) (c : E) (ht : touches S c) : step k h S D c = 0 := by
  have he : update k h S c = path k h S c.val := by
    funext s
    have ha : genuineSignal k s c = path k h S c.val s c := by simp [path,mixed,ht]
    rw [update,ha,Function.update_eq_self]
  rw [step,he,sub_self]

theorem total (D : ViewObserver k) :
    ∑ c : E, step k h S D c =
      signed k D (genuineSignal k) - signed k D (mixed k h S) := by
  let F := fun t ↦ signed k D (path k h S t)
  have he : ∀ c : E, step k h S D c = F (c.val+1) - F c.val := by
    intro c
    simp only [F,single,step]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ F (i+1) - F i),Finset.sum_range_sub]
  have hx : path k h S ((cubic k).choose 2) = genuineSignal k := by
    funext s c
    exact ite_eq_left c.isLt
  have hz : path k h S 0 = mixed k h S := by funext s c; simp [path]
  unfold F
  rw [hx,hz]

theorem approximation (D : ViewObserver k) :
    |target k D - (|∑ c : E, step k h S D c|)| ≤
      measured k D (source (mixed k h S) (narrow k)) := by
  rw [total]
  change |(|signed k D (genuineSignal k)|) - _| ≤ |signed k D (mixed k h S)|
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_cancel])

theorem circular_iff (N : Polynomial ℕ) {P : Polynomial ℕ} (hl : Hard cubic)
    (D : ∀ k, ViewObserver k) (hd : Small D P) {slack : ℕ → ℕ} (hh : Slack slack)
    (U : ∀ k, Finset (Fin (cubic k))) (hs : ∀ᶠ k in Filter.atTop, 2^(U k).card ≤ N.eval k) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |∑ c : Triangle.Index (cubic k), step k (slack k) (U k) (D k) c|) := by
  rw [Sum.circular_iff hl D hd]
  have hb := stars N hl D hd hh U hs
  constructor
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans
      ((abs_sub_comm _ _).le.trans (approximation i _ _ _)))
  · intro hc
    refine negligible_of_le ?_ (negligible_ofReal_add hb hc)
    intro i
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add.mp ((le_abs_self _).trans (approximation i _ _ _))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice.Separate.Sum.Near.Margin.Menu

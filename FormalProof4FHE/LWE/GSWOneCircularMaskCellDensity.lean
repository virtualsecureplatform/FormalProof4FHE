import FormalProof4FHE.LWE.GSWOneCircularMaskCellEdges
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! # Independent sets and density of residual product graphs -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density
open Extrapolate Prediction Restriction GSWQuadraticPreimage GSWSelfKey GSWSampling
open Reorder.Block.Fixed Reorder.Block.Fixed.Circuit BoundedMoment Arithmetic

section Graphs
variable {d l : ℕ}

def edge (c : Triangle.Index d) := s((Half.pair c).1, (Half.pair c).2)

theorem free_of_sparse (R : Graph d)
    (hs : R.card + SimpleGraph.turanNumber d l < d.choose 2) :
    ∃ S : Finset (Fin d), Free R S ∧ l + 1 ≤ S.card := by
  classical
  let T := (⊤ : SimpleGraph (Fin d)).edgeFinset
  let B := R.image edge
  let G := SimpleGraph.fromEdgeSet (↑(T \ B) : Set (Sym2 (Fin d)))
  have hg [Fintype G.edgeSet] : G.edgeFinset = T \ B := by
    ext e
    induction e using Sym2.inductionOn with
    | _ i j =>
      simp [G,T,SimpleGraph.mem_edgeFinset,SimpleGraph.fromEdgeSet_adj]
      tauto
  have h : ¬ G.CliqueFree (l+1) := by
    intro hc
    have hu := hc.card_edgeFinset_le
    rw [Fintype.card_fin] at hu
    have hv : (T \ B).card ≤ SimpleGraph.turanNumber d l := by
      rw [← hg]
      convert hu using 2
      congr 1
      exact Subsingleton.elim _ _
    have hb : B.card ≤ R.card := Finset.card_image_le
    have ht : T.card = d.choose 2 := by
      simpa only [Fintype.card_fin] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := Fin d)
    have hdiff := Finset.le_card_sdiff B T
    omega
  unfold SimpleGraph.CliqueFree at h
  push Not at h
  obtain ⟨S,hS⟩ := h
  refine ⟨S,?_,hS.card_eq.ge⟩
  intro c hc
  by_contra! hv
  obtain ⟨i,j,hij,rfl⟩ := Triangle.covers c
  simp only [Half.pair_rank] at hv
  have ht := hS.isClique hv.1 hv.2 hij.ne
  rw [SimpleGraph.fromEdgeSet_adj] at ht
  have hn := (Finset.mem_sdiff.mp ht.1).2
  exact hn (Finset.mem_image.mpr ⟨_,hc,by simp [edge,Half.pair_rank]⟩)

end Graphs

section Cover
variable {q d m : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
  (F : Recycle.Vec q (d.choose 2) → Bits d × BatchTranscript (ZMod q) d m → ℝ)
local notation "Tri" => BatchTranscript (ZMod q) d (d.choose 2)
local notation "H" => mass χ a F

def trim (R : Graph d) (i : Fin d) : Graph d :=
  R.filter fun c ↦ (Half.pair c).1 ≠ i ∧ (Half.pair c).2 ≠ i

def guess (R : Graph d) (i : Fin d) (b : Bool) : Tri :=
  restrict R (tangent a (fun j ↦ if j = i then b else false))

theorem extend_free {R : Graph d} {S : Finset (Fin d)} (hf : Free R S) (i : Fin d) :
    Free (trim R i) (insert i S) := by
  intro c hc
  obtain ⟨hc,hx,hy⟩ := Finset.mem_filter.mp hc
  simpa [hx,hy] using hf c hc

omit [NeZero q] in
theorem correct (R : Graph d) (L : Tri) (i : Fin d) (s : Bits d) :
    signal a R s + payload L s =
      signal a (trim R i) s + payload (L + guess a R i (s i)) s := by
  have h : (fun j ↦ if j = i then s i else false) =
      record s (fun j ↦ decide (j = i)) := by
    funext j
    by_cases he : j = i <;> simp [he,record]
  have ha : payload (L + guess a R i (s i)) s =
      payload L s + payload (guess a R i (s i)) s := by
    simp only [payload,Prod.fst_add,Prod.snd_add,vecMul_add]
    abel
  rw [ha]
  funext c
  simp only [Pi.add_apply,guess,h,restricted,exact_part]
  by_cases hc : c ∈ R <;> by_cases hx : (Half.pair c).1 = i <;>
    by_cases hy : (Half.pair c).2 = i <;> simp [signal,trim,hc,hx,hy,part,add_comm]


theorem sum_bound (pos : ∀ v x, 0 ≤ F v x) (R : Graph d) (L : Tri) (i : Fin d) :
    H R L ≤ H (trim R i) (L + guess a R i true) +
      H (trim R i) (L + guess a R i false) := by
  unfold mass
  rw [← expectation_add]
  apply Span.mono_E
  intro x
  rw [correct a R L i x.1]
  cases x.1 i
  · exact le_add_of_nonneg_left (pos _ _)
  · exact le_add_of_nonneg_right (pos _ _)

theorem extend_bound (pos : ∀ v x, 0 ≤ F v x) (l : ℕ) (hl : l ≤ d)
    (β : ℝ) (hp : 0 ≤ β)
    (base : ∀ R : Graph d, ∀ S : Finset (Fin d), Free R S → l ≤ S.card →
      ∀ L : Tri, H R L ≤ β)
    (h : ℕ) (R : Graph d) (S : Finset (Fin d)) (hf : Free R S) (hs : l ≤ S.card + h)
    (L : Tri) : H R L ≤ 2^h * β := by
  induction h generalizing R S L with
  | zero => simpa using base R S hf (by omega) L
  | succ h ih =>
    by_cases hh : l ≤ S.card
    · exact (base R S hf hh L).trans (le_mul_of_one_le_left hp (one_le_pow₀ (by norm_num)))
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (s := S) (t := Finset.univ) (by simp; omega)
    have ht (b : Bool) := ih (trim R i) (insert i S) (extend_free hf i)
      (by rw [Finset.card_insert_of_notMem hi]; omega) (L + guess a R i b)
    rw [pow_succ',mul_assoc,two_mul]
    exact (sum_bound a χ F pos R L i).trans (add_le_add (ht true) (ht false))

end Cover

theorem twice (d : ℕ) : 2 * d.choose 2 + d = d^2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.choose_succ_succ,Nat.choose_one_right]
    nlinarith

theorem many {d l : ℕ} (R : Graph d) (hl : 0 < l)
    (hn : ∀ S : Finset (Fin d), l+1 ≤ S.card → ¬ Free R S) :
    d^2 ≤ l * (2 * R.card + d) := by
  have h : d.choose 2 ≤ R.card + SimpleGraph.turanNumber d l := by
    by_contra! hs
    obtain ⟨S,hf,hc⟩ := free_of_sparse R hs
    exact hn S hc hf
  have ht : 2 * l * SimpleGraph.turanNumber d l ≤ (l-1)*d^2 :=
    SimpleGraph.mul_turanNumber_le
  have he := congrArg (fun x : ℕ ↦ x * d^2) (Nat.sub_add_cancel hl)
  dsimp at he
  nlinarith only [ht,he,Nat.mul_le_mul_left (2*l) h,
    congrArg (fun x : ℕ ↦ l*x) (twice d)]

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Shared.Suffix

theorem count_lower (k : ℕ) (hk : 1 ≤ k) (R : Graph (blockSize k))
    (hd : blockSize k ^ 2 ≤ Reorder.Block.cubic k * (2 * R.card + blockSize k)) :
    (k+1)^7 ≤ R.card := by
  have hdim : blockSize k + 1 = 2 * (k+1)^5 := by
    unfold blockSize
    have ht := cubic_lt k
    rw [Nat.sub_add_cancel (by omega),← Flip.Original.size_eq]
    simp [Flip.Original.size]
  have h₂ := Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 2
  have h₃ := Nat.pow_le_pow_left (show 2 ≤ k+1 by omega) 3
  have hi : 4*(k+1)^3 ≤ (k+1)^5 := by
    rw [show (5:ℕ) = 2+3 from rfl,pow_add]
    exact Nat.mul_le_mul_right _ h₂
  have ha : 3*(k+1)^5 ≤ 2 * blockSize k := by omega
  have hb : 4*(k+1)^5 + 3*(k+1)^3 ≤ 3 * blockSize k := by omega
  unfold Reorder.Block.cubic at hd
  apply le_of_mul_le_mul_left _ (show 0 < 12*(k+1)^3 by positivity)
  nlinarith only [Nat.mul_le_mul_left (2 * blockSize k) hb,Nat.mul_le_mul_right (4 * (k+1)^5) ha,hd]


def Difficult (k : ℕ) (R : Graph (blockSize k)) : Prop :=
  (k+1)^7 ≤ R.card ∧
  ∀ S : Finset (Fin (blockSize k)), Free R S →
    S.card + Relative.skip k < Reorder.Block.cubic k

theorem difficult_of_uncovered (k : ℕ) (R : Graph (blockSize k))
    (hn : ∀ S : Finset (Fin (blockSize k)), Free R S →
      S.card + Relative.skip k < Reorder.Block.cubic k) : Difficult k R := by
  have hk : 1 ≤ k := by
    by_contra! hz
    have := hn ∅ (by simp [Free])
    rw [show k = 0 by omega] at this
    simp [Relative.skip,Reorder.Block.cubic] at this
  refine ⟨count_lower k hk R (many R (by unfold Reorder.Block.cubic; positivity) ?_),hn⟩
  intro S hs hf
  have := hn S hf
  omega

variable (P : Polynomial ℕ)

theorem sparse (hl : Hard Reorder.Block.cubic) :
    ∃ η : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (η k)) ∧
      ∀ k (D : ViewObserver k), Within P k D → ∀ (E : LayoutAt blockSize k)
        (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
        (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
        let G := fun v x ↦
          (response (narrow k) (cutoff k) (native k) (publicSamples k) E D (slots k (Suffix.fits k).le)
            (0,v) t i z y x)^2
        ∀ R : Graph (blockSize k), ¬ Difficult k R → ∀ L : TableAt blockSize k,
          mass (narrow k) (cutoff k) G R L ≤ η k := by
  obtain ⟨ε,hε,hu⟩ := late P (fun k ↦ (Suffix.fits k).le) hl
  let β := fun k ↦ max (ε k) 0
  have hb : negligible (fun k ↦ ENNReal.ofReal (β k)) := by
    simpa only [β,ENNReal.ofReal_max,ENNReal.ofReal_zero,max_eq_left zero_le] using hε
  refine ⟨fun k ↦ 2^(Relative.skip k) * β k,?_,?_⟩
  · refine negligible_of_le ?_ (negligible_polynomial_mul hb ((Polynomial.X+1)*2))
    intro k
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_ofNat,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    apply mul_le_mul_left
    unfold Relative.skip
    rw [pow_succ]
    exact_mod_cast Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (by omega : k+1 ≠ 0))
  intro k D hd E t i z y G R hn L
  have hx := mt (difficult_of_uncovered k R) hn
  push Not at hx
  obtain ⟨S,hf,hs⟩ := hx
  have hj : Reorder.Block.cubic k ≤ blockSize k := by
    have := cubic_lt k
    unfold blockSize
    omega
  exact extend_bound (cutoff k) (narrow k) G (fun _ _ ↦ sq_nonneg _) _ hj (β k) (le_max_right _ _)
    (fun T W hW hw K ↦ (hu k D hd E t i z y T W hW hw K).trans (le_max_left _ _))
    _ R S hf hs L


section Matching
variable {d : ℕ}

def vertices (R : Graph d) :=
  R.image (fun e ↦ (Half.pair e).1) ∪ R.image (fun e ↦ (Half.pair e).2)

def Separate (R : Graph d) : Prop :=
  ∀ e ∈ R, ∀ f ∈ R, e ≠ f →
    (Half.pair e).1 ≠ (Half.pair f).1 ∧ (Half.pair e).1 ≠ (Half.pair f).2 ∧
    (Half.pair e).2 ≠ (Half.pair f).1 ∧ (Half.pair e).2 ≠ (Half.pair f).2

theorem maximal (R : Graph d) :
    ∃ T ⊆ R, Separate T ∧ Free R (vertices T)ᶜ := by
  classical
  let U := R.powerset.filter Separate
  have hu : U.Nonempty := ⟨∅,by simp [U,Separate]⟩
  obtain ⟨T,ht,hm⟩ := Finset.exists_max_image U Finset.card hu
  obtain ⟨hsub,hs⟩ := Finset.mem_filter.mp ht
  have htR := Finset.mem_powerset.mp hsub
  refine ⟨T,htR,hs,?_⟩
  intro e he
  simp only [Finset.mem_compl,not_not]
  by_contra! hn
  have hfree (f : Triangle.Index d) (hf : f ∈ T) :
      (Half.pair e).1 ≠ (Half.pair f).1 ∧ (Half.pair e).1 ≠ (Half.pair f).2 ∧
      (Half.pair e).2 ≠ (Half.pair f).1 ∧ (Half.pair e).2 ≠ (Half.pair f).2 :=
    ⟨fun h ↦ hn.1 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,h.symm⟩)),
     fun h ↦ hn.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hf,h.symm⟩)),
     fun h ↦ hn.2 (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨f,hf,h.symm⟩)),
     fun h ↦ hn.2 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨f,hf,h.symm⟩))⟩
  have ha : e ∉ T := fun h ↦ (hfree e h).1 rfl
  have hc : insert e T ∈ U := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset he htR),?_⟩
    intro x hx y hy hne
    rcases Finset.mem_insert.mp hx with rfl|hx' <;> rcases Finset.mem_insert.mp hy with rfl|hy'
    · exact False.elim (hne rfl)
    · exact hfree _ hy'
    · obtain ⟨h₁,h₂,h₃,h₄⟩ := hfree _ hx'
      exact ⟨h₁.symm,h₃.symm,h₂.symm,h₄.symm⟩
    · exact hs _ hx' _ hy' hne
  have hh := hm _ hc
  rw [Finset.card_insert_of_notMem ha] at hh
  omega

theorem matching (k : ℕ) (R : Graph (blockSize k)) (hr : Difficult k R) :
    ∃ T ⊆ R, Separate T ∧ blockSize k + Relative.skip k < 2*T.card + Reorder.Block.cubic k := by
  obtain ⟨T,ht,hs,hf⟩ := maximal R
  refine ⟨T,ht,hs,?_⟩
  have hc : (vertices T).card ≤ 2*T.card := by
    rw [two_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have hn := hr.2 _ hf
  rw [Finset.card_compl,Fintype.card_fin] at hn
  omega

end Matching


variable (p : ℕ)

def LossBound (A : ∀ k, ViewObserver k) (δ : ℕ → ℝ) : Prop :=
  ∀ k (E : LayoutAt blockSize k)
    (t : Recycle.Coins ((blockSize k).choose 2) (count k)) (i : Fin (count k))
    (z : BatchTranscript (ZMod (modulus k)) (dimension k) (count k)) (y : ZMod (modulus k)),
    let G := fun v x ↦
      (response (narrow k) (cutoff k) (native k) (publicSamples k) E (A k) (slots k (Suffix.fits k).le)
        (0,v) t i z y x)^2
    ∀ R : Graph (blockSize k), Difficult k R → ∀ L : TableAt blockSize k,
      Optimal (cutoff k) (narrow k) G p R L →
      let H := mass (narrow k) (cutoff k) G R L
      δ k < H → ∀ T ⊆ R, Separate T →
        blockSize k + Relative.skip k < 2*T.card + Reorder.Block.cubic k →
        R.card * (∑ e ∈ T, (H - moved (cutoff k) (narrow k) G R L e)) <
          T.card * (3 * p * H)

theorem cubic_matching (hl : Hard Reorder.Block.cubic)
    (δ : ℕ → ℝ) (hδ : negligible (fun k ↦ ENNReal.ofReal (δ k)))
    (A : ∀ k, ViewObserver k) (hd : Small A P) (hm : LossBound p A δ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (A k))) := by
  obtain ⟨η,hη,hu⟩ := sparse P hl
  refine cubic_edge p hl (fun k ↦ max (δ k) (η k)) ?_ A hd ?_
  · refine negligible_of_le ?_ (negligible_add hδ hη)
    intro k
    rw [ENNReal.ofReal_max,Pi.add_apply]
    exact max_le le_self_add le_add_self
  intro k E t i z y G R L ho hh _
  have hr : Difficult k R := by
    by_contra hn
    exact (lt_of_le_of_lt (le_max_right _ _) hh).not_ge (hu k (A k) (hd k) E t i z y R hn L)
  obtain ⟨T,ht,hs,hc⟩ := matching k R hr
  have hloss := hm k E t i z y R hr L ho (lt_of_le_of_lt (le_max_left _ _) hh) T ht hs hc
  have hp := Finset.sum_le_sum (s := T) fun e he ↦
    penalty (cutoff k) (narrow k) G p (fun _ _ ↦ sq_nonneg _) R L ho e (ht he)
  rw [Finset.sum_const,nsmul_eq_mul,← Finset.mul_sum] at hp
  exact False.elim (hloss.not_ge hp)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.MaskCell.Block.TableGame.Shared.Edges.Density

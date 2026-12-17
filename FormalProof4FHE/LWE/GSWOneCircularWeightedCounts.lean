import FormalProof4FHE.LWE.GSWOneCircularWeightedIncident

/-! # Removing dense pair coefficients by conditioning on subset counts -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Counts
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open GSWSelfKey Extrapolate ListShift
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit (Small)
open IntervalCover.Circuit (HardAt)

section Generic
variable {n q c m : ℕ}
local notation "V" => Vec q n
local notation "I" => Triangle.Index n

/-- A sum over directed off-diagonal entries, grouped by unordered pair. -/
theorem directed (f : Fin n → Fin n → ZMod q) :
    (∑ e : I, (f (Half.pair e).1 (Half.pair e).2 + f (Half.pair e).2 (Half.pair e).1)) =
      ∑ i, ∑ j, if i = j then 0 else f i j := by
  have upper (g : Fin n → Fin n → ZMod q) :
      (∑ e : I, g (Half.pair e).1 (Half.pair e).2) =
      ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [← Fintype.sum_prod_type' (fun i j ↦ if i < j then g i j else 0)]
    symm
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p hp ↦ rank p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro p hp r hr he
      obtain ⟨h1,h2⟩ := Triangle.unique _ _ he
      exact Prod.ext h1 h2
    · intro e _
      obtain ⟨i,j,h,rfl⟩ := covers e
      exact ⟨(i,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩, rfl⟩
    · intro p hp
      rw [Half.pair_rank]
  rw [Finset.sum_add_distrib, upper f, upper (fun i j ↦ f j i)]
  conv_lhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs <;> first | omega | simp_all only [add_zero, zero_add]

def indicator (G : Finset (Fin n)) (i : Fin n) : ZMod q :=
  if i ∈ G then 1 else 0

def number (G : Finset (Fin n)) (s : Fin n → Bool) : Fin (n+1) :=
  ⟨(G.filter (fun i ↦ s i = true)).card, Nat.lt_succ_of_le (by
    simpa using Finset.card_le_univ (G.filter (fun i ↦ s i = true)))⟩

theorem total (G : Finset (Fin n)) (s : Fin n → Bool) :
    (∑ j, binaryEmbed s j * indicator (q := q) G j) = ((number G s).val : ZMod q) := by
  simp only [indicator, binaryEmbed, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, number]
  simp

def coefficients (G : Finset (Fin n)) (D : Matrix (Fin n) (Fin m) (ZMod q)) :
    Matrix I (Fin m) (ZMod q) :=
  Matrix.of fun e j ↦
    indicator G (Half.pair e).2 * D (Half.pair e).1 j +
    indicator G (Half.pair e).1 * D (Half.pair e).2 j

def masks (a : ℕ) (G : Finset (Fin n)) (D : Matrix (Fin n) (Fin m) (ZMod q))
    (w : Fin (n+1)) : Matrix (Fin n) (Fin m) (ZMod q) :=
  Matrix.of fun i j ↦ 2^a * ((w.val : ZMod q) - indicator G i) * D i j

theorem single (a : ℕ) (G : Finset (Fin n)) (D : Matrix (Fin n) (Fin m) (ZMod q))
    (s : Fin n → Bool) :
    signal a s ᵥ* coefficients G D = -(binaryEmbed s ᵥ* masks a G D (number G s)) := by
  funext j
  let f (i l : Fin n) := -(2^a * binaryEmbed (R := ZMod q) s i * binaryEmbed s l) *
    (indicator G l * D i j)
  have he (e : I) : signal a s e * coefficients G D e j =
      f (Half.pair e).1 (Half.pair e).2 + f (Half.pair e).2 (Half.pair e).1 := by
    obtain ⟨i,l,h,rfl⟩ := covers e
    simp only [f, coefficients, of_apply, Half.pair_rank, signal_rank]
    ring
  simp only [vecMul, dotProduct, Pi.neg_apply, he, directed, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hz (l : Fin n) : (if i = l then 0 else f i l) =
      f i l - if i = l then f i i else 0 := by
    by_cases hi : i = l
    · subst l; simp
    · simp [hi]
  simp only [hz, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    masks, of_apply, ← total]
  have hm : ∑ l, f i l = -(2^a * binaryEmbed s i * D i j) *
      ∑ l, binaryEmbed s l * indicator G l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    unfold f
    ring
  rw [hm]
  unfold f
  cases hi : s i <;> simp only [binaryEmbed, hi, Bool.false_eq_true, ite_false, ite_true] <;> ring

variable (G : Fin c → Finset (Fin n))
  (D : Fin c → Matrix (Fin n) (Triangle.Index n) (ZMod q)) (a : ℕ)

def dense : Matrix I I (ZMod q) := ∑ t : Fin c, coefficients (m := n.choose 2) (G t) (D t)

def linear (w : Fin c → Fin (n+1)) : Matrix (Fin n) I (ZMod q) := ∑ t : Fin c, masks (m := n.choose 2) a (G t) (D t) (w t)

theorem distribute {r : ℕ} (v : Vec q r) (M : Fin c → Matrix (Fin r) I (ZMod q)) :
    v ᵥ* (∑ t, M t) = ∑ t, v ᵥ* M t := by
  let F : Matrix (Fin r) I (ZMod q) →+ Vec q (n.choose 2) :=
    { toFun := fun A ↦ v ᵥ* A
      map_zero' := vecMul_zero _
      map_add' := fun x y ↦ vecMul_add x y v }
  exact map_sum F M Finset.univ

theorem aggregate (s : Fin n → Bool) :
    signal a s ᵥ* dense G D =
      -(binaryEmbed s ᵥ* linear G D a (fun t ↦ number (G t) s)) := by
  simp only [dense, linear, distribute, single, Finset.sum_neg_distrib]

variable (S : Finset (Fin n)) (B : Matrix (Triangle.Index n) (Triangle.Index n) (ZMod q)) (s : Fin n → Bool)
local notation "Raw" => BatchTranscript (ZMod q) n (n.choose 2)
local notation "Data" => (S → Bool) × (Fin c → Fin (n+1))

def correction (x : Data) : Raw :=
  let z := Incident.translation S a (B - dense G D) x.1
  (z.1 + linear G D a x.2, z.2)

def summary : Data := (fun i ↦ s i, fun t ↦ number (G t) s)

def kept : Vec q (n.choose 2) :=
  signal a s ᵥ* B - signal a (Incident.outside S s) ᵥ* (B - dense G D)

theorem decomposition :
    let z := correction G D a S B (summary G S s)
    z.2 - binaryEmbed s ᵥ* z.1 = kept G D a S B s := by
  simp only [correction, summary, vecMul_add, ← sub_sub]
  have hi := Incident.phase S s a (B - dense G D)
  dsimp only at hi
  rw [hi, sub_eq_add_neg, ← aggregate, Incident.retained, sub_vecMul, kept]
  simp only [vecMul_sub]
  abel

variable [NeZero q]

theorem law (χ : ProbComp (ZMod q)) (K : Raw → ProbComp Bool) :
    score (Tangent.Twin.fixed χ (n.choose 2) s)
      (shifted K (correction G D a S B (summary G S s))) =
    score (Tangent.Twin.fixed χ (n.choose 2) s) (shifted K (0, kept G D a S B s)) := by
  let z := correction G D a S B (summary G S s)
  have h : z.2 - binaryEmbed s ᵥ* z.1 = kept G D a S B s := decomposition G D a S B s
  unfold score
  apply congrArg ENNReal.toReal
  apply probOutput_congr rfl
  simp only [Tangent.Twin.fixed, bind_assoc, pure_bind, shifted, Prod.mk_add_mk, add_zero]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross _ (AddGroup.addRight_bijective z.1)]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun e ↦ ?_
  rw [vecMul_add, ← h]
  change evalDist (K (A+z.1, binaryEmbed s ᵥ* A + e + z.2)) = _
  congr 3
  abel

end Generic

open Tangent.Clique.Direct

structure Plan (k c : ℕ) where
  block : Incident.Block k
  groups : Coeff k → Fin c → Finset (Fin (dimension k))
  rows : Coeff k → Fin c →
    Matrix (Fin (dimension k)) (Triangle.Index (dimension k)) (ZMod (modulus k))

noncomputable def slots (c b : ℕ) :=
  Incident.slots b * (Flip.Original.size + 1)^c

variable (O : ∀ k, ViewObserver k) (k : ℕ) {c : ℕ} (b : ℕ) (P : Plan k c)

abbrev Record (B : Coeff k) :=
  (↥(P.block B) → Bool) × (Fin c → Fin (dimension k + 1))

noncomputable def encodeRecord (h : Incident.Fits k b P.block) (B : Coeff k) :
    Record k P B ↪ Fin ((slots c b).eval k) := by
  have hc := Fintype.card_le_of_embedding (Incident.encodeBits k b P.block h B)
  have hs : Fintype.card (Record k P B) ≤ (slots c b).eval k := by
    rw [Fintype.card_fin] at hc
    simp only [Record, Fintype.card_prod, slots, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_one, Flip.Original.size_eq]
    refine Nat.mul_le_mul hc ?_
    simp only [Fintype.card_fun, Fintype.card_fin, le_refl]
  exact (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hs)

noncomputable def menu (h : Incident.Fits k b P.block) : Menu k ((slots c b).eval k) where
  choices B j := correction (P.groups B) (P.rows B) (cutoff k) (P.block B) B
    (Function.invFun (encodeRecord k b P h B) j)
  pick B s := encodeRecord k b P h B (summary (P.groups B) (P.block B) s)

noncomputable def gap :=
  |𝔼 B : Coeff k, 𝔼 s : Fin (dimension k) → Bool,
    (response O k B s (exactShift k B s) -
     response O k B s (0, kept (P.groups B) (P.rows B) (cutoff k) (P.block B) B s))|

theorem identity (h : Incident.Fits k b P.block) :
    ListShift.residual O k (menu k b P h) = gap O k P := by
  have he (B : Coeff k) (s : Fin (dimension k) → Bool) :
      response O k B s ((menu k b P h).choices B ((menu k b P h).pick B s)) =
      response O k B s (0, kept (P.groups B) (P.rows B) (cutoff k) (P.block B) B s) := by
    simp only [menu, Function.leftInverse_invFun (encodeRecord k b P h B).injective
      (summary (P.groups B) (P.block B) s)]
    exact law (P.groups B) (P.rows B) (cutoff k) (P.block B) B s (narrow k) (FreeMask.check k O B)
  simp only [ListShift.residual, gap, he]

theorem circular_iff_counts {A : Polynomial ℕ} (hl : HardAt samples) (hd : Small O A)
    (plans : ∀ j, Plan j c) (h : ∀ j, Incident.Fits j b (plans j).block) :
    negligible (fun j ↦ ENNReal.ofReal (advantage (native j) (dimension j)
      (publicSamples j) (fresh j) (O j))) ↔
    negligible (fun j ↦ ENNReal.ofReal (gap O j (plans j))) := by
  rw [ListShift.circular_iff_residual O hl hd (slots c b) (fun j ↦ menu j b (plans j) (h j))]
  simp_rw [fun j ↦ identity O j b (plans j) (h j)]

end FormalProof4FHE.LWE.GSWOneCircular.Triangle.FreeMask.Extract.HighRow.Counts

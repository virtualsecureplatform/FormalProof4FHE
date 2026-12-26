module

public import FormalProof4FHE.TFHE.PBSStockhamError
public import FormalProof4FHE.TFHE.PBSFFTBackend

@[expose] public section

/-!
# A local accuracy contract for the interleaved FFT backend

Each packed twist and butterfly output is charged at 2^(-49) times
the input mass. Each complex multiplication or multiply-add is charged
at 2^(-50). Conversion to an integer is required to cost at most the
selected radius in the interval [-2^51, 2^51] used by the AVX2 magic bias.
This file proves that this interval is sufficient and derives the
global 2^(-44) contract, or 2^(-45) with up to 31 rows. The local inequalities and data flow
remain obligations for an implementation.
-/

namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

noncomputable section

def butterflyTol : ℝ := 1/2^49
def dotTol : ℝ := 1/2^50
def target : ℝ := 1/2^44

theorem butterfly_ok : transformError butterflyTol ≤ target := by
  norm_num [transformError, growth, butterflyTol, target]

theorem dot_ok {n : ℕ} (hn : n ≤ 62) : dotError dotTol n ≤ target := by
  have h : 0 ≤ dotTol := by unfold dotTol; positivity
  refine le_trans (b := (1+dotTol)^62 - 1) (sub_le_sub ?_ le_rfl) ?_
  · exact pow_le_pow_right₀ (by linarith : 1 ≤ 1+dotTol) hn
  · norm_num [dotTol, target]

theorem butterfly_tight {d : ℕ} (hd : d ≤ 45) : transformError butterflyTol ≤ 1/2^d := by
  refine le_trans (b := 1/2^45) ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd))
  norm_num [transformError, growth, butterflyTol]

theorem dot_tight {d n : ℕ} (hd : d ≤ 45) (h : d ≤ 44 ∨ n ≤ 31) (hn : n ≤ 62) :
    dotError dotTol n ≤ 1/2^d := by
  rcases h with h|h
  · exact (dot_ok hn).trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h))
  refine le_trans (b := 1/2^45) ?_ (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd))
  have ht : 0 ≤ dotTol := by unfold dotTol; positivity
  refine le_trans (b := (1+dotTol)^31 - 1) (sub_le_sub ?_ le_rfl) ?_
  · exact pow_le_pow_right₀ (by linarith : 1 ≤ 1+dotTol) h
  · norm_num [dotTol]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι → Poly}
  {L : ℕ} {j : Index} {integer : ℤ} {conv : Conversion}

/-- The packed data of a single-convolution or fused call, including the
integer conversion before discarding the high bits. -/
structure Call (a b : ι → Poly) (j : Index) (integer : ℤ) (conv : Conversion) where
  x : ι → Packed
  y : ι → Packed
  z : Packed
  result : ℝ
  left : ∀ i, Encode butterflyTol (a i) (x i)
  right : ∀ i, Encode butterflyTol (b i) (y i)
  accumulate : ∀ k, Accumulate dotTol (fun i => x i k) (fun i => y i k) Finset.univ (z k)
  inverse : Decode butterflyTol z j result
  convert : |result| ≤ 2^51 → |(integer:ℝ) - result| ≤ conv.radius

theorem δ_nonneg : 0 ≤ butterflyTol := by unfold butterflyTol; positivity
theorem ε_nonneg : 0 ≤ target := by unfold target; positivity

theorem Call.range (q : Call a b j integer conv)
    (ha : ∀ i k, |(a i k:ℝ)| ≤ L) (hb : ∀ i k, |(b i k:ℝ)| ≤ 2^31)
    (hn : Fintype.card ι ≤ 62) (hl : Fintype.card ι * L ≤ 1023) :
    |q.result| ≤ 2^51 := by
  have hz := spectrum_bound (X := expand ∘ q.x) (Y := expand ∘ q.y)
    (fun i => (q.left i).forward δ_nonneg butterfly_ok (ha i))
    (fun i => (q.right i).forward δ_nonneg butterfly_ok (hb i))
    (expanded_dot q.accumulate (by unfold dotTol; positivity) (dot_ok hn)) ε_nonneg
  have hv := q.inverse.error δ_nonneg butterfly_ok
  calc
    _ ≤ |q.result - Fourier.inverse (expand q.z) j| + |Fourier.inverse (expand q.z) j| :=
      by simpa only [Real.norm_eq_abs] using
        norm_le_norm_sub_add q.result (Fourier.inverse (expand q.z) j)
    _ ≤ target * mass (expand q.z) / 1024 + mass (expand q.z) / 1024 :=
      add_le_add hv (inverse_le _ _)
    _ = (1+target)/1024 * mass (expand q.z) := by ring
    _ ≤ (1+target)/1024 * (scale ι L (2^31) * (1+target)^3) :=
      mul_le_mul_of_nonneg_left hz (by unfold target; positivity)
    _ = (Fintype.card ι:ℝ) * L * (1024 * 2^31 * (1+target)^4) := by unfold scale; ring
    _ ≤ 1023 * (1024 * 2^31 * (1+target)^4) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (by positivity)
    _ ≤ _ := by norm_num [target]

def Call.approx_of (q : Call a b j integer conv) {δ ε : ℝ}
    (hd : 0 ≤ δ) (hl' : ∀ i, Encode δ (a i) (q.x i))
    (hr' : ∀ i, Encode δ (b i) (q.y i)) (hi : Decode δ q.z j q.result)
    (hf : transformError δ ≤ ε) (hdot : dotError dotTol (Fintype.card ι) ≤ ε)
    (ha : ∀ i k, |(a i k:ℝ)| ≤ L) (hb : ∀ i k, |(b i k:ℝ)| ≤ 2^31)
    (hn : Fintype.card ι ≤ 62) (hl : Fintype.card ι * L ≤ 1023) :
    Approx a b L (2^31) ε j integer conv where
  left := expand ∘ q.x
  right := expand ∘ q.y
  combined := expand q.z
  result := q.result
  left_ok i := (hl' i).forward hd hf (ha i)
  right_ok i := (hr' i).forward hd hf (hb i)
  dot_ok := expanded_dot q.accumulate (by unfold dotTol; positivity) hdot
  inverse_ok := hi.error hd hf
  conversion := q.convert (q.range ha hb hn hl)

def Call.approx (q : Call a b j integer conv) {d : ℕ}
    (hd : d ≤ 45) (he : d ≤ 44 ∨ Fintype.card ι ≤ 31)
    (ha : ∀ i k, |(a i k:ℝ)| ≤ L) (hb : ∀ i k, |(b i k:ℝ)| ≤ 2^31)
    (hn : Fintype.card ι ≤ 62) (hl : Fintype.card ι * L ≤ 1023) :
    Approx a b L (2^31) (1/2^d) j integer conv :=
  q.approx_of δ_nonneg q.left q.right q.inverse (butterfly_tight hd) (dot_tight hd he hn) ha hb hn hl

variable {p : Params} {d : ℕ}

/-- The input conventions are the ones used by the actual key generation
and CMUX calls. The local accuracy requirements concern only bounded
signed vectors. -/
structure Local (lib : Library p) (conv : Conversion := .unit) : Prop where
  single : ∀ key mask : Poly, (∀ j, |(key j:ℝ)| ≤ 1) → (∀ j, |(mask j:ℝ)| ≤ 2^31) →
    ∀ j, Nonempty (Call (fun _ : Unit => key) (fun _ => mask) j (lib.mul key mask j) conv)
  batch : ∀ d rows : Row p → Poly, (∀ z j, |(d z j:ℝ)| ≤ maxDigit p) →
    (∀ z j, |(rows z j:ℝ)| ≤ 2^31) → ∀ j, Nonempty (Call d rows j (lib.fused d rows j) conv)

theorem Local.accurate {lib : Library p} (h : Local lib conv) (hp : supportsStockham p d = true) :
    Accurate lib (1/2^d) conv := by
  simp only [supportsStockham, decide_eq_true_eq] at hp
  refine ⟨by positivity, ?_, ?_⟩
  · intro key mask ha hb j
    obtain ⟨q⟩ := h.single key mask ha hb j
    have hq := q.approx (L := 1) hp.1 (by simp) (fun _ => by simpa using ha)
      (fun _ => hb) (by simp) (by simp)
    rw [Nat.cast_one] at hq
    exact ⟨hq⟩
  · intro d rows ha hb j
    obtain ⟨q⟩ := h.batch d rows ha hb j
    exact ⟨q.approx hp.1 (by simpa [Row] using hp.2.1) ha hb
      (by simpa [Row] using hp.2.2.1) (by simpa [Row] using hp.2.2.2)⟩

end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Words.Fourier.Stockham

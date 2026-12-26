import FormalProof4FHE.LWE.GSWOneCircularWalshProductGraph

/-! # Choosing binary linear measurements after seeing the view -/

open scoped BigOperators Classical ComplexConjugate

namespace FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

open Prediction
open Parity (walsh combine emptyBits)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit.Switch.Slice (coefficient inversion)
open LeftoverHash (binarySubsetSum)

section

variable {n m r : ℕ}
local notation "K" => Bits n
local notation "Fn" => Bits n → ℝ
local notation "Coords" => Finset (Fin n)

def Supported (I : Coords) (s : K) := ∀ j ∉ I, s j = false

def Distinct (L : K → Bits m) (I : Coords) :=
  ∀ u v, Supported I u → Supported I v → L u = L v → u = v

theorem distinct_size (L : K → Bits m) {I : Coords} (hi : Distinct L I) : I.card ≤ m := by
  let g := fun (u : I → Bool) (j : Fin n) ↦ if hj : j ∈ I then u ⟨j,hj⟩ else false
  have ha (u) : Supported I (g u) := fun j hj ↦ dite_eq_right hj
  have hu : Function.Injective (L ∘ g) := by
    intro u v huv
    have he := hi _ _ (ha u) (ha v) huv
    ext i
    simpa [g,i.property] using congrFun he i
  have hc := Fintype.card_le_of_injective _ hu
  simp only [Bits,Fintype.card_fun,Fintype.card_coe,Fintype.card_fin,Fintype.card_bool] at hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hc

def Respects (L : K → Bits m) :=
  ∀ u v, L u = L v → L (combine u v) = L emptyBits

theorem maximal (L : K → Bits m) (hl : Respects L) :
    ∃ I : Coords, I.card ≤ m ∧ ∀ i ∉ I, ∃ u, Supported (insert i I) u ∧
      L u = L emptyBits ∧ u i = true := by
  let A := Finset.univ.filter fun I ↦ Distinct L I
  have he : Distinct L ∅ := by
    intro u v hu hv _
    exact funext fun i ↦ (hu i (by simp)).trans (hv i (by simp)).symm
  obtain ⟨I,hI,h⟩ := Finset.exists_max_image A Finset.card ⟨∅,by simp [A,he]⟩
  have hi := (Finset.mem_filter.mp hI).2
  refine ⟨I,distinct_size L hi,fun i hi' ↦ ?_⟩
  have hn : ¬Distinct L (insert i I) := by
    intro hx
    have hs := h (insert i I) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩)
    rw [Finset.card_insert_of_notMem hi'] at hs
    omega
  unfold Distinct at hn
  push Not at hn
  obtain ⟨u,v,hu,hv,hL,huv⟩ := hn
  have hd : Supported (insert i I) (combine u v) := by
    intro j hj
    simp [combine,hu j hj,hv j hj]
  refine ⟨combine u v,hd,hl _ _ hL,?_⟩
  by_contra! hf
  have hs : Supported I (combine u v) := by
    intro j hj
    by_cases hij : j = i
    · subst j; simpa using hf
    exact hd j (by simp [hij,hj])
  have hz := hi _ _ hs (fun _ _ ↦ rfl) (hl _ _ hL)
  exact huv (funext fun j ↦ by simpa [combine,emptyBits] using congrFun hz j)

theorem periodic {f : Fn} {u w : K} (hf : ∀ s, f (combine u s) = f s)
    (hw : w ∈ spectrum f) : (walsh w u : ℝ) = 1 := by
  have h := NativeBias.shift_coefficient f u w
  rw [show (fun s ↦ f (combine u s)) = f from funext hf] at h
  apply mul_right_cancel₀ (Finset.mem_filter.mp hw).2
  rw [one_mul]
  exact h.symm

theorem forced_bit (I : Coords) (i : Fin n) {u w v : K}
    (hu : Supported (insert i I) u) (hi : u i = true)
    (hw : (walsh w u : ℝ) = 1) (hv : (walsh v u : ℝ) = 1)
    (he : ∀ j ∈ I, w j = v j) : w i = v i := by
  have hh : (walsh u (combine w v) : ℝ) = 1 := by
    rw [NativeBias.character,NativeSpan.walsh_swap u w,NativeSpan.walsh_swap u v,hw,hv,one_mul]
  have hz (j : Fin n) (_ : j ∈ Finset.univ) (hj : j ≠ i) :
      Parity.bitSign (u j && combine w v j) = 1 := by
    by_cases h : j ∈ I
    · simp [combine,he j h,Parity.bitSign]
    rw [hu j (by simp [h,hj])]
    rfl
  rw [walsh,Finset.prod_eq_single i hz (by simp),hi] at hh
  cases ha : w i <;> cases hb : v i <;> norm_num [combine,ha,hb,Parity.bitSign] at hh <;> rfl

theorem omits (L : K → Bits m) (hl : Respects L) (hm : m + r ≤ n) {f : Fn}
    (hf : ∀ u, L u = L emptyBits → ∀ s, f (combine u s) = f s) : Omits r f := by
  obtain ⟨I,hi,h⟩ := maximal L hl
  refine ⟨Iᶜ,by rw [Finset.card_compl,Fintype.card_fin]; omega,?_⟩
  intro w hw v hv he
  have hc (j) (hj : j ∈ I) := he j (by simpa using hj)
  ext i
  by_cases hii : i ∈ I
  · exact hc i hii
  obtain ⟨u,hu,hl',hi'⟩ := h i hii
  exact forced_bit I i hu hi' (periodic (hf u hl') hw) (periodic (hf u hl') hv) hc

def answers (Z : Fin m → K) (s : K) : Bits m := fun j ↦ decide (walsh (Z j) s = 1)

theorem answers_eq (Z : Fin m → K) {u v : K} (h : answers Z u = answers Z v) (j : Fin m) :
    walsh (Z j) u = walsh (Z j) v := by
  have he := congrFun h j
  rcases Parity.unit (Z j) u with hx|hx <;> rcases Parity.unit (Z j) v with hy|hy <;>
    norm_num [answers,hx,hy] at he <;> rw [hx,hy]

theorem respects_answers (Z : Fin m → K) : Respects (answers Z) := by
  intro u v h
  have hs (j) : walsh (Z j) (combine u v) = 1 := by
    have he := NativeBias.character (Z j) u v
    rw [answers_eq Z h,← sq,NativeSpan.walsh_sq] at he
    exact_mod_cast he
  funext j
  simp only [answers,hs]
  simp [walsh,emptyBits,Parity.bitSign]

/-- Both the list of measurements and the decision procedure can be
chosen separately at each row. The list is fixed before seeing the answers. -/
def Reads (m : ℕ) (f : Fn) :=
  ∃ Z : Fin m → K, ∀ u v, (∀ j, walsh (Z j) u = walsh (Z j) v) → f u = f v

theorem of_reads {f : Fn} (hm : m + r ≤ n) (hf : Reads m f) : Omits r f := by
  obtain ⟨Z,h⟩ := hf
  refine omits (answers Z) (respects_answers Z) hm (fun u hu s ↦ h _ _ (fun j ↦ ?_))
  have he := NativeBias.character (Z j) u s
  have hz : walsh (Z j) emptyBits = 1 := by simp [walsh,emptyBits,Parity.bitSign]
  rw [answers_eq Z hu,hz,Int.cast_one,one_mul] at he
  exact_mod_cast he

end

end FormalProof4FHE.LWE.GSWOneCircular.WalshProduct

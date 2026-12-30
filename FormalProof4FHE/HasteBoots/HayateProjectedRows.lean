module
public import FormalProof4FHE.HasteBoots.HayateFoldSampling

@[expose] public section
/-!
# Projected and augmented rows over a multiplicative orbit

Equations (5) and (14) of Guruswami and Zheng. The code and all weights
are fixed before sampling. Linearity suffices for the fold argument.
A concrete decoding list bound remains a separate input.
-/
namespace FormalProof4FHE.HasteBoots.HayateOrbit
open HayateAffineFold Finset
open scoped Classical
noncomputable section

variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y]
  {k n : ℕ}

/-- Evaluate the message polynomial. The exponent map can reserve slots
for the checks in the augmented construction. -/
def row (e : Fin k → ℕ) (x : F) : (Fin k → F) →ₗ[F] F :=
  ∑ j : Fin k, x ^ e j • LinearMap.proj j

theorem row_apply (e : Fin k → ℕ) (x : F) (m : Fin k → F) :
    row e x m = ∑ j : Fin k, x ^ e j * m j := by
  simp [row,LinearMap.sum_apply]

/-- The first weight is one. The window has width w+1. -/
def projected (root : F) {w : ℕ} (weight : Fin n → Fin w → F)
    (i : Fin n) : (Fin k → F) →ₗ[F] F :=
  row Fin.val (root ^ i.val) +
    ∑ u : Fin w, weight i u • row Fin.val (root ^ ((i.val + 1 + u.val) % n))

/-- Exponents e skip check slots. Each check is evaluated at its
reserved monomial and added to the parent evaluation. -/
def augmented (root : F) (e : Fin k → ℕ) (b d : ℕ) {h : ℕ}
    (weight : Fin h → Fin (2*d) → F) (i : Fin n) : (Fin k → F) →ₗ[F] F :=
  row e (root ^ i.val) +
    ∑ j : Fin h, (root ^ i.val) ^ (b*j.val) •
      ∑ u : Fin (2*d), weight j u • row e (root ^ ((j.val*d + u.val) % n))

theorem fold (code : Fin n → (Fin k → F) →ₗ[F] F)
    (a b : Fin k → F) (z : F) (i : Fin n) :
    code i (line a (b-a) z) = code i a + z * (code i b - code i a) := by
  simp [line]

/-- Specialize the adaptive theorem to the projected monomial encoder.
The received slope g is the difference of the two received rows. -/
theorem projected_bound (root : F) {w : ℕ} (weight : Fin n → Fin w → F)
    (f g : Fin n → F) (A : ℕ) (cap : A ≤ n)
    (book : Finset (F × (Fin k → F)))
    (listed : covers univ (projected root weight) f g A book)
    (read : (Fin k → F) →ₗ[F] Y)
    (few : (remaining book read).card < (n - A + 1).choose 2)
    (r t : Y) (none : ¬ ∃ a b, joint univ (projected root weight) read f g r t A a b)
    (s : Finset F)
    (child : ∀ z ∈ s, ∃ v, candidate univ (projected root weight) read f g r t A z v) :
    s.card ≤ n - A + 1 := by
  simpa using preserve univ (projected root weight) f g A listed
    (by simpa) read (by simpa) r t none s child

end
end FormalProof4FHE.HasteBoots.HayateOrbit

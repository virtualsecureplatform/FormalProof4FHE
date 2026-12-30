module
public import FormalProof4FHE.HasteBoots.HayateSwitchFast
public import FormalProof4FHE.HasteBoots.HayateSwitchComplete

@[expose] public section
/-! Both optimized schedules admit the compressed verifier. Coordinatewise terminal checks are equivalent to extension equality. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch
open Finset Module HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open Plan Route NativeFields HayateDesign
variable {E : Type} [Field E] [Algebra Goldilocks E]
variable (g : Fin 6 → Goldilocks) (a : Setup)

def encoding (i : Fin 6) : Encoding Goldilocks (plan (E := E) g a i) where
  width := (stage i).w - 1
  g := g i
  a := a i
  column := rfl
  index := rfl
  length := (all_samples i).1.symm

theorem link {i j : Fin 6} (h : (stage i).K = 2^(depth j) * (stage j).K)
    (m : (stage i).K.log2 = (stage j).K.log2 + depth j) :
    Link (rowMajor (plan (E := E) g a i) (plan g a j) h) :=
  ⟨h,(all_samples j).1.symm,m,rfl⟩


def keyFormat : (switching (E := E) g a).Format Goldilocks :=
  (⟨encoding g a 0, link g a (i := 0) (j := 1) (by decide +kernel) (by decide +kernel)⟩,
    encoding g a 1)

def mainFormat : (rotation (E := E) g a).Format Goldilocks :=
  (⟨encoding g a 2, link g a (i := 2) (j := 3) (by decide +kernel) (by decide +kernel)⟩,
    ⟨encoding g a 3, link g a (i := 3) (j := 4) (by decide +kernel) (by decide +kernel)⟩,
    ⟨encoding g a 4, link g a (i := 4) (j := 5) (by decide +kernel) (by decide +kernel)⟩,
    encoding g a 5)

theorem terminal (i : Fin 6) (b : Basis (Fin 6) Goldilocks E) (x : Input i → E) (y : Col i → E)
    (ids : Fin (stage i).draws → Col i) :
    (∀ d : Fin 6, ∀ j ∈ picks ids,
      baseCode g a i j (fun k => b.equivFun (x k) d) = b.equivFun (y j) d) ↔
    ∀ j ∈ picks ids, code g a i j x = y j := by
  have lane (d : Fin 6) (j : Col i) : b.equivFun (code g a i j x) d =
      baseCode g a i j (fun k => b.equivFun (x k) d) :=
    lifted_coord (g i) (a i) j ((LinearMap.proj d).comp b.equivFun.toLinearMap) x
  constructor
  · intro h j hj
    exact b.equivFun.injective (funext fun d => (lane d j).trans (h d j hj))
  intro h d j hj
  rw [← lane,h j hj]

variable [Fintype E]

theorem optimized_key (y : BaseWord 0) (w : Input 0 → E) (v : Bits (depth 0) → E)
    (u : (switching (E := E) g a).Opening) :
    (switching g a).verifyFast (keyFormat g a) (embed E y) w v u =
    (switching g a).verify (embed E y) w v u :=
  verify_eq ..

theorem optimized_main (y : BaseWord 2) (w : Input 2 → E) (v : Bits (depth 2) → E)
    (u : (rotation (E := E) g a).Opening) :
    (rotation g a).verifyFast (mainFormat g a) (embed E y) w v u =
    (rotation g a).verify (embed E y) w v u :=
  verify_eq ..


end
end FormalProof4FHE.HasteBoots.HayateSwitch

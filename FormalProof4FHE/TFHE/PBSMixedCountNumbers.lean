module
public import FormalProof4FHE.TFHE.PBSMixedCountBegin
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.MixedCount
open Double Triple.Dormant Transcript Harmonic
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000
set_option exponentiation.threshold 200000

theorem third : value 3 4 11 ≤ 3101131736356392 ∧ value 61 4 11 ≤ 3101131736356392 := by
  decide +kernel

theorem inverse : value 21 11 4 ≤ 3101131736356392 ∧ value 43 11 4 ≤ 3101131736356392 := by
  decide +kernel

theorem run0 : ∀ b : Fin 4, many ⟨b.val+0,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run4 : ∀ b : Fin 4, many ⟨b.val+4,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run8 : ∀ b : Fin 4, many ⟨b.val+8,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run12 : ∀ b : Fin 4, many ⟨b.val+12,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run16 : ∀ b : Fin 4, many ⟨b.val+16,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run20 : ∀ b : Fin 4, many ⟨b.val+20,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run24 : ∀ b : Fin 4, many ⟨b.val+24,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run28 : ∀ b : Fin 4, many ⟨b.val+28,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run32 : ∀ b : Fin 4, many ⟨b.val+32,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run36 : ∀ b : Fin 4, many ⟨b.val+36,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run40 : ∀ b : Fin 4, many ⟨b.val+40,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run44 : ∀ b : Fin 4, many ⟨b.val+44,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run48 : ∀ b : Fin 4, many ⟨b.val+48,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run52 : ∀ b : Fin 4, many ⟨b.val+52,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run56 : ∀ b : Fin 4, many ⟨b.val+56,by omega⟩ := by
  unfold many large
  decide +kernel

theorem run60 : ∀ b : Fin 4, many ⟨b.val+60,by omega⟩ := by
  unfold many large
  decide +kernel

theorem all (a : C) (ha : large a) : value a 8 8 ≤ 46356162580665324 := by
  by_cases h0 : a.val < 4
  · have h := run0 ⟨a.val-0,by omega⟩
    have he : many a := by convert h using 1
    exact he ha
  by_cases h4 : a.val < 8
  · have h := run4 ⟨a.val-4,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h8 : a.val < 12
  · have h := run8 ⟨a.val-8,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h12 : a.val < 16
  · have h := run12 ⟨a.val-12,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h16 : a.val < 20
  · have h := run16 ⟨a.val-16,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h20 : a.val < 24
  · have h := run20 ⟨a.val-20,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h24 : a.val < 28
  · have h := run24 ⟨a.val-24,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h28 : a.val < 32
  · have h := run28 ⟨a.val-28,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h32 : a.val < 36
  · have h := run32 ⟨a.val-32,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h36 : a.val < 40
  · have h := run36 ⟨a.val-36,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h40 : a.val < 44
  · have h := run40 ⟨a.val-40,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h44 : a.val < 48
  · have h := run44 ⟨a.val-44,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h48 : a.val < 52
  · have h := run48 ⟨a.val-48,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h52 : a.val < 56
  · have h := run52 ⟨a.val-52,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  by_cases h56 : a.val < 60
  · have h := run56 ⟨a.val-56,by omega⟩
    have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
    exact he ha
  have h := run60 ⟨a.val-60,by omega⟩
  have he : many a := by convert h using 1; exact Fin.ext (by simp; omega)
  exact he ha
end Circuit.MixedCount
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History

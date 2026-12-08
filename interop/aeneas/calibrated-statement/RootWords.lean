namespace HasteBootsExtractedStatement
open FormalProof4FHE.HasteBoots
open NativeFields (Goldilocks)
open NativeNTTRoots (goldilocksRoot goldilocksRoot_primitive)

/-- The words emitted by constant evaluation of the pinned Rust finder
are the same field elements as the calibrated mathematical root tower. -/
theorem calibrated_root_words :
    (rootWord5 : Goldilocks) = goldilocksRoot 5 ∧
    (rootWord9 : Goldilocks) = goldilocksRoot 9 ∧
    (rootWord10 : Goldilocks) = goldilocksRoot 10 := by
  refine ⟨?_, ?_, NativeNTTRoots.goldilocksMain_tower⟩
  · calc
      _ = NativeNTTRoots.goldilocksMain ^ 32 := by decide +kernel
      _ = _ := by rw [NativeNTTRoots.goldilocksMain_tower]; unfold goldilocksRoot; rw [← pow_mul]; rfl
  · calc
      _ = NativeNTTRoots.goldilocksMain ^ 2 := by decide +kernel
      _ = _ := by rw [NativeNTTRoots.goldilocksMain_tower]; unfold goldilocksRoot; rw [← pow_mul]; rfl

theorem calibrated_root_orders :
    IsPrimitiveRoot (rootWord5 : Goldilocks) 64 ∧
    IsPrimitiveRoot (rootWord9 : Goldilocks) 1024 ∧
    IsPrimitiveRoot (rootWord10 : Goldilocks) 2048 := by
  obtain ⟨small,source,helper⟩ := calibrated_root_words
  rw [small,source,helper]
  exact ⟨goldilocksRoot_primitive 5 (by decide), goldilocksRoot_primitive 9 (by decide),
    goldilocksRoot_primitive 10 (by decide)⟩

end HasteBootsExtractedStatement

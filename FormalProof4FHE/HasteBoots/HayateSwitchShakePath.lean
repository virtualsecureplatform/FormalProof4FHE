module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeCalls
public import FormalProof4FHE.HasteBoots.HayateSwitchCodePath

@[expose] public section
/-! Both branches of the release hash_8x body preserve the order of
the eight digests and the full query log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

abbrev Frame := Code.Entry Data (List Input)
abbrev Path (p : Primitive) := Code.Path (vm p) Code.shakeEight
variable (p : Primitive) (f : ℕ → Input)

def enter (f : ℕ → Input) : Frame := ⟨0,[(1,lanes (bytes ∘ f))],[]⟩

def test (f : ℕ → Input) (b : Bool) : Frame :=
  ⟨4,[(1,lanes (bytes ∘ f)),(2,.flag b)],[]⟩

def packed (p : Primitive) (f : ℕ → Input) : Frame :=
  ⟨11,[(11,rawArray ((tab f).map p.hash))],tab f⟩

def done (p : Primitive) (f : ℕ → Input) (pc : ℕ) : Frame :=
  ⟨pc,[(0,.custom (.outputs ((tab f).map p.hash)))],tab f⟩

theorem start_path : Path p (enter f) 2 (test f (same (tab f))) := by
  intro b
  let m := (enter f).before (vm p) Code.shakeEight b 1
  change Code.Entry.has _ (Code.resume 2 4 (show Option (V × Mem) from do
    let ok ← check (bytes ∘ f) (wrap (lanes (bytes ∘ f)))
    pure (.flag ok,m)))
  rw [check_eq]
  exact ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem packed_path (h : same (tab f) = true) :
    Path p (test f true) 3 (packed p f) := by
  intro b
  let m := (test f true).before (vm p) Code.shakeEight b 2
  change Code.Entry.has _ (Code.resume 11 11 (show Option (V × Mem) from do
    let (out,log) ← simd p (bytes ∘ f)
    pure (out,{m with state := m.state ++ log})))
  rw [simd_eq p f h]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem wrap_path : Path p (packed p f) 1 (done p f 17) := by
  intro b
  let m := (packed p f).before (vm p) Code.shakeEight b 0
  change Code.Entry.has _ (Code.resume 0 17 (show Option (V × Mem) from do
    let out ← many (wrap (rawArray ((tab f).map p.hash)))
    pure (.custom (.outputs out),m)))
  rw [raw_eq _ (by rw [List.length_map,tab_len])]
  exact ⟨rfl,rfl,rfl,trivial⟩

theorem fallback_path : Path p (test f false) 3 (done p f 15) := by
  intro b
  let m := (test f false).before (vm p) Code.shakeEight b 2
  change Code.Entry.has _ (Code.resume 0 15 (show Option (V × Mem) from do
    let (out,log) ← fallback p.hash (wrap (lanes (bytes ∘ f)))
    pure (.custom (.outputs out),{m with state := m.state ++ log})))
  rw [fallback_eq]
  exact ⟨rfl,rfl,rfl,trivial⟩

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

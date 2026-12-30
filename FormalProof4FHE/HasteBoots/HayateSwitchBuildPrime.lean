module
public import FormalProof4FHE.HasteBoots.HayateSwitchBuildGate

@[expose] public section
/-! Each of the twelve fixed bases passes on the Goldilocks
prime. Trace all short-circuit edges and the direct final return. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

namespace Build
open NativeFields (goldilocksModulus)
open ConcreteNTTLimbArithmetic (radix Limb)
open ConcreteNTTU256Mul64 (Word multiply)
open ConcreteNTTU256Mul128 (Wide)
open ConcreteNTTDiv64Initialization (State)
open Source.Code (Entry Path Total)

namespace Gate

attribute [local irreducible] Round.check

def site (i dst pc a : ℕ) (b : Bank Unit) :=
  Code.resume dst pc ((Round.check (divisor gold) (.word 32) (.word oddPart) (.word a)).map
    (·,(ready i).before vm p b 0))

def accepted (i dst pc : ℕ) (b : Bank Unit) : Progress Unit Unit :=
  .atBlock pc (((ready i).before vm p b 0).write dst (.flag true))

theorem follow (i j dst pc a : ℕ) (lo : 2 ≤ a) (hi : a ≤ 37)
    (call : ∀ b, vm.run p ((ready i).start b) 1 = site i dst pc a b)
    (branch : ∀ b, (ready j).has (vm.run p (accepted i dst pc b) 1)) :
    Path vm p (ready i) 2 (ready j) := by
  intro b
  rw [Machine.run_add _ 1 1,call,site,pass lo hi]
  exact branch b

theorem base2 : Path vm p (ready 60) 2 (ready 63) :=
  follow 60 63 79 62 2 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base3 : Path vm p (ready 63) 2 (ready 68) :=
  follow 63 68 83 66 3 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base5 : Path vm p (ready 68) 2 (ready 73) :=
  follow 68 73 87 72 5 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base7 : Path vm p (ready 73) 2 (ready 77) :=
  follow 73 77 91 76 7 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base11 : Path vm p (ready 77) 2 (ready 81) :=
  follow 77 81 95 80 11 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base13 : Path vm p (ready 81) 2 (ready 85) :=
  follow 81 85 99 84 13 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base17 : Path vm p (ready 85) 2 (ready 89) :=
  follow 85 89 103 88 17 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base19 : Path vm p (ready 89) 2 (ready 93) :=
  follow 89 93 107 92 19 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base23 : Path vm p (ready 93) 2 (ready 97) :=
  follow 93 97 111 96 23 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base29 : Path vm p (ready 97) 2 (ready 101) :=
  follow 97 101 115 100 29 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base31 : Path vm p (ready 101) 2 (ready 105) :=
  follow 101 105 119 104 31 (by decide) (by decide) (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)

theorem base37 : Returns vm p (ready 105) (.flag true) := by
  intro b
  have call : vm.run p ((ready 105).start b) 1 = site 105 0 108 37 b := rfl
  refine ⟨1+2,?_⟩
  rw [Machine.run_add,call,site,pass (by decide) (by decide)]
  rfl

attribute [local irreducible] row ready

theorem check_eq : check modulus = some (.flag true) := by
  have rounds := ((base2.trans base3).trans (base5.trans base7)).trans
    (((base11.trans base13).trans (base17.trans base19)).trans ((base23.trans base29).trans base31))
  exact (base37.after ((factor 0 32 rfl).trans rounds)).start trials

end Gate

end Build
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source

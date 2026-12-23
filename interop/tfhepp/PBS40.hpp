#pragma once

// Parameter adapter for the model in docs/PBSCheck.md. No changes to TFHEpp.
// The failure bound is per invocation under the stated noise assumptions.
// This adapter does not assess cryptographic security or verify the compiler.
#include <tfhe/gate.hpp>

#if defined(USE_BLOCK_BINARY) || defined(USE_LVL1_SIGMA256) || \
    defined(USE_KEY_BUNDLE) || defined(USE_OPTIMAL_DECOMPOSITION)
#error "PBS40 requires conventional, unbundled 128bit.hpp parameters and signed decomposition"
#endif
#if !defined(USE_SPQLIOS_INTL) || !defined(USE_INTERLEAVED_FORMAT) || \
    !defined(__AVX2__) || !defined(__FMA__) || defined(USE_AVX512) || defined(__FAST_MATH__)
#error "PBS40 requires the SPQLIOS-Intl interleaved AVX2/FMA branch and standard rounding"
#endif

namespace TFHEpp::pbs40 {
using Low = lvl0param;

template <uint32_t Levels, uint32_t Bits>
struct Level : lvl1param {
    static constexpr uint32_t l = Levels, lₐ = Levels;
    static constexpr uint32_t Bgbit = Bits, Bgₐbit = Bits;
    static constexpr uint32_t Bg = 1u << Bits, Bgₐ = Bg;
};

template <class Ring, uint32_t Rows=8, uint32_t Bits=2> struct Switch : lvl10param {
    using domainP = Ring;
    static constexpr uint32_t t = Rows, basebit = Bits;
};
template <class Ring> struct Bootstrap : lvl01param {
    using targetP = Ring;
};
}

namespace TFHEpp {
template <uint32_t Levels, uint32_t Bits>
inline constexpr bool is_lvl1_ring_v<pbs40::Level<Levels,Bits>> = true;
}

namespace TFHEpp::pbs40 {
// scripts/pbs-check search tfhepp 40 fresh rn45
using High = Level<3,8>;
using KS = Switch<High>;
using BR = Bootstrap<High>;
static_assert(Low::n == 630 && Low::k == 1 && sizeof(Low::T) == 2);
static_assert(Low::key_value_min == 0 && Low::key_value_max == 1);
static_assert(High::n == 1024 && High::k == 1 && sizeof(High::T) == 4);
static_assert(High::key_value_min == -1 && High::key_value_max == 1);
static_assert(High::l̅ == 1 && High::l̅ₐ == 1 && High::μ == (1 << 29));
static_assert(KS::basebit == 2 && BR::Addends == 1 && BlindRotationModulus<BR> == 2048);
static_assert(sizeof(SubsetKeySwitchingKey<KS>) == 7955648);
static_assert(sizeof(BootstrappingKeyFFT<BR>) == 61931520);

// scripts/pbs-check --radius 90 search tfhepp 40 fresh rn45
// Each use with a previously produced input needs independent key errors.
using Refresh = Level<7,4>;
using RefreshKS = Switch<Refresh,4,4>;
using RefreshBR = Bootstrap<Refresh>;
static_assert(sizeof(SubsetKeySwitchingKey<RefreshKS>) == 15911296);
static_assert(sizeof(BootstrappingKeyFFT<RefreshBR>) == 144506880);

// scripts/pbs-check --radius 115 search tfhepp 50 nand rn45
// Up to 1024 steps at 2^-40 over the whole run, with fresh key errors
// per step and initial registers within 1/115 of their encodings.
using Sequence = Level<9,3>;
using SequenceKS = Switch<Sequence,2,8>;
using SequenceBR = Bootstrap<Sequence>;
static_assert(sizeof(SubsetKeySwitchingKey<SequenceKS>) == 127290368);
static_assert(sizeof(BootstrappingKeyFFT<SequenceBR>) == 185794560);

// The first 630 high key coefficients must equal the low key. The stock
// EvalIdentityKeySwitch dispatch is type-specific, so select the subset
// switch explicitly. The table is in coefficient order, as for --lut.
inline void evaluate(TLWE<High>& out, const TLWE<High>& in,
                     const SubsetKeySwitchingKey<KS>& switching,
                     const BootstrappingKeyFFT<BR>& rotation,
                     const Polynomial<High>& table) {
    TLWE<Low> switched;
    SubsetIdentityKeySwitch<KS>(switched, in, switching);
    GateBootstrappingTLWE2TLWE<BR>(out, switched, rotation, table);
}

inline void renew(TLWE<Refresh>& out, const TLWE<Refresh>& in,
                  const SubsetKeySwitchingKey<RefreshKS>& switching,
                  const BootstrappingKeyFFT<RefreshBR>& rotation,
                  const Polynomial<Refresh>& table) {
    TLWE<Low> switched;
    SubsetIdentityKeySwitch<RefreshKS>(switched, in, switching);
    GateBootstrappingTLWE2TLWE<RefreshBR>(out, switched, rotation, table);
}
}

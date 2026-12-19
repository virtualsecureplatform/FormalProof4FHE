// Integration tests against TFHEpp. These finite checks do not certify a tail.
#include "../interop/tfhepp/PBS40.hpp"
#include <algorithm>
#include <array>
#include <cfenv>
#include <cmath>
#include <complex>
#include <cstdint>
#include <iostream>
#include <memory>
#include <stdexcept>
#include <string_view>
#include <type_traits>
// Include this translation unit once to inspect the transform before
// conversion using its internal table builder and inverse routine.
#include "fft_processor_spqlios_intl.cpp"

using namespace TFHEpp;
using pbs40::Low;
static_assert(lvl1param::l == 3 && lvl1param::lₐ == 3 && lvl1param::l̅ == 1 && lvl1param::l̅ₐ == 1);
static_assert(lvl1param::Bgbit == 6 && lvl1param::Bgₐbit == 6);
static_assert(lvl1param::μ == (1 << 29));
static_assert(lvl10param::t == 7 && lvl10param::basebit == 2);
static_assert(std::is_same_v<lvl10param::targetP, Low> &&
              std::is_same_v<lvl10param::domainP, lvl1param>);
static_assert(std::is_same_v<Low::T, uint16_t> && std::is_same_v<lvl1param::T, uint32_t>);
static_assert(!hasell<Low>::value && !hasell<lvl1param>::value &&
              !has_bfv_key_hamming_weight<Low>::value &&
              !has_bfv_key_hamming_weight<lvl1param>::value);
static_assert(Low::errordist == ErrorDistribution::ModularGaussian &&
              lvl1param::errordist == ErrorDistribution::ModularGaussian);
static_assert(lvl01param::Addends == 1 && BlindRotationModulus<lvl01param> == 2048);

static void require(bool ok, const char *what) {
    if (!ok) throw std::runtime_error(what);
}

static void checkEnvironment() {
    static_assert(std::numeric_limits<double>::is_iec559 &&
                  std::numeric_limits<double>::digits == 53 && sizeof(double) == 8);
    const auto mxcsr = _mm_getcsr();
    require(std::fegetround() == FE_TONEAREST && (mxcsr & _MM_ROUND_MASK) == _MM_ROUND_NEAREST,
            "expected round to nearest");
    require((mxcsr & (_MM_FLUSH_ZERO_MASK | _MM_DENORMALS_ZERO_MASK)) == 0,
            "expected gradual underflow");
    require(Low::α == std::ldexp(853272570516939., -63) && lvl10param::α == Low::α &&
            lvl1param::α == std::ldexp(1., -25), "noise scales changed");
}

// A constant spectrum isolates positions 0 and 512 after the inverse.
// Exercise the actual torus32 conversion at ties and the range limits.
static void checkConversion() {
    alignas(64) std::array<double,1024> spectrum;
    alignas(64) std::array<uint32_t,1024> out;
    for (double x : {0., 0.25, 0.5, 0.75, 1.5, 2.5, 3.5, 0x1p31 - 0.5,
                     0x1p32 + 1.5, 0x1p51 - 1.5, 0x1p51 - 0.5, 0x1p51 - 0.25, 0x1p51}) {
        for (int sign : {-1,1}) {
            for (unsigned j = 0; j < 512; ++j) {
                spectrum[2*j] = sign*x;
                spectrum[2*j+1] = -sign*x;
            }
            fftplvl1.execute_direct_torus32(out.data(), spectrum.data());
            const auto y = int64_t(std::nearbyint(sign*x));
            for (unsigned j = 0; j < out.size(); ++j)
                require(out[j] == uint32_t(j == 0 ? y : j == 512 ? -y : 0), "AVX2 ties-to-even");
        }
    }
}

static int64_t residual(uint32_t value, unsigned bits) {
    const int64_t step = int64_t{1} << bits;
    return (value + step/2) % step - step/2;
}

// Independent long-double DFT checks on sampled inputs. SPQLIOS-Intl
// packs precisely the roots with exponents 4*k+1. Their conjugates
// supply the other 512 entries of the Lean reference.
using Wide = std::complex<long double>;
// Diagnostics use the same local bounds as stock_accuracy. Expand
// (1+step)^n - 1 by recurrence to avoid cancellation near one.
static constexpr long double stageTol = 33 * 0x1p-55L;
static constexpr long double dotTol = 0x1p-50L;
static constexpr long double growth(long double step, unsigned n) {
    long double r = 0;
    for (unsigned i = 0; i < n; ++i) r += (1 + r) * step;
    return r;
}
static constexpr long double transformTol = growth(2 * stageTol, 5) * (1 + stageTol) + stageTol;
static_assert(growth(dotTol, 6) <= transformTol);
static const auto roots = [] {
    std::array<Wide, 2048> table;
    for (unsigned i = 0; i < 2048; ++i)
        table[i] = std::polar(1.L, std::acos(-1.L) * i / 1024);
    return table;
}();

static Wide entry(const std::array<double,1024>& x, unsigned k) {
    return {x[2*k], x[2*k+1]};
}

// Replay the interleaved lanes as scalar doubles, including the order
// of operations in cmul. Compare each local result to a direct sum
// on the actual inputs to that pass, then compare to the native output.
using Lane = std::complex<double>;
using Packed = std::array<Lane,512>;
// Check that every coefficient in both layouts uses the same periodic
// value as the table exported to Lean. Scaling by 512 is exact here.
static const auto nativeRoots = [] {
    std::array<Lane,2048> table;
    for (unsigned i = 0; i < 2048; ++i)
        table[i] = {accurate_cos(i,2048), accurate_sin(i,2048)};
    return table;
}();

static void checkLayout() {
    INTL_FFT_PRECOMP t{};
    build_tables(1024, &t);
    std::unique_ptr<void, decltype(&std::free)> allocation(t.buf, &std::free);
    for (int dir : {1,-1}) {
        const double *p = dir == 1 ? t.trig_inv + 1024 : t.trig_fwd;
        for (unsigned s = 1; s <= 64; s *= 4) {
            const unsigned q = 512/(4*s);
            for (unsigned j = 0; j < q; ++j) for (unsigned m = 1; m < 4; ++m) {
                const auto i = (j/2)*12 + 4*(m-1) + 2*(j%2);
                require(Lane{p[i],p[i+1]} == nativeRoots[(dir*4*s*m*j)%2048],
                        "butterfly table layout");
            }
            p += 12*(q/2);
        }
        if (dir == 1) p = t.trig_inv;
        for (unsigned j = 0; j < 512; ++j)
            require(Lane{p[2*j],p[2*j+1]} * (dir == 1 ? 1. : 512.) == nativeRoots[(dir*j)%2048],
                    "twist table layout");
    }
}

static void printScaled(double value) {
    require(std::abs(value) <= 2, "non-finite or oversized table entry");
    const double scaled = std::ldexp(value,107);
    const auto n = static_cast<__int128>(scaled);
    require(double(n) == scaled, "table coefficient needs more than 107 fractional bits");
    if (n < 0) std::cout << '-';
    auto v = n < 0 ? -n : n;
    char digits[36];
    unsigned i = 0;
    do {
        digits[i++] = char('0' + v % 10);
        v /= 10;
    } while (v);
    while (i) std::cout << digits[--i];
}

static void exportTable() {
    for (const auto& root : nativeRoots) {
        printScaled(root.real());
        std::cout << ' ';
        printScaled(root.imag());
        std::cout << '\n';
    }
}

static Lane product(Lane a, Lane b) {
    return {std::fma(a.real(), b.real(), -a.imag()*b.imag()),
            std::fma(a.real(), b.imag(),  a.imag()*b.real())};
}
static Lane twiddle(const double *table, Wide root) {
    const Lane t{table[0],table[1]};
    require(std::abs(Wide(t)-root) <= 0x1p-51L * std::abs(root), "twiddle table");
    return t;
}
static void checkStages(Packed src, const double *result, int dir) {
    INTL_FFT_PRECOMP t{};
    build_tables(1024, &t);
    std::unique_ptr<void, decltype(&std::free)> allocation(t.buf, &std::free);
    const auto root = [dir](unsigned i) { return roots[(dir*i) % 2048]; };
    const auto twist = [&](const double *coeff, long double scale) {
        for (unsigned j = 0; j < 512; ++j) {
            Wide w = root(j) * scale;
            const Lane v = product(src[j], twiddle(coeff+2*j, w));
            require(std::abs(Wide(v) - Wide(src[j])*w) <= stageTol * std::abs(Wide(src[j]))*scale,
                    "twist error");
            src[j] = v;
        }
    };
    if (dir == 1) twist(t.trig_inv, 1);
    const double *coeff = dir == 1 ? t.trig_inv + 1024 : t.trig_fwd;
    Packed dst;
    for (unsigned s = 1; s <= 64; s *= 4) {
        const unsigned q = 512 / (4*s);
        for (unsigned j = 0; j < q; ++j) for (unsigned p = 0; p < s; ++p) {
            std::array<Lane,4> x;
            long double mass = 0;
            for (unsigned h = 0; h < 4; ++h) {
                x[h] = src[p+s*(j+h*q)];
                mass += std::abs(Wide(x[h]));
            }
            const Lane diff = x[1] - x[3], rot{-dir*diff.imag(),dir*diff.real()};
            Lane y[] = {(x[0]+x[2]) + (x[1]+x[3]), (x[0]-x[2]) + rot,
                        (x[0]+x[2]) - (x[1]+x[3]), (x[0]-x[2]) - rot};
            for (unsigned m = 0; m < 4; ++m) {
                if (m && (j || s == 1)) {
                    const unsigned slot = (j/2)*12 + 4*(m-1) + 2*(j%2);
                    y[m] = product(y[m], twiddle(coeff+slot, root(4*s*m*j)));
                }
                Wide exact = 0;
                for (unsigned h = 0; h < 4; ++h)
                    exact += Wide(x[h]) * root(4*s*m*(j+h*q));
                require(std::abs(Wide(y[m])-exact) <= stageTol * mass, "radix-4 butterfly");
                dst[p+s*(m+4*j)] = y[m];
            }
        }
        src.swap(dst);
        coeff += 12*(q/2);
    }
    for (unsigned p = 0; p < 256; ++p) {
        const Lane a = src[p], b = src[p+256];
        const auto tol = stageTol * (std::abs(Wide(a))+std::abs(Wide(b)));
        src[p] = a + b;
        src[p+256] = a - b;
        require(std::abs(Wide(src[p]) - (Wide(a)+Wide(b))) <= tol &&
                std::abs(Wide(src[p+256]) - (Wide(a)-Wide(b))) <= tol, "radix-2 butterfly");
    }
    if (dir == -1) twist(coeff, 1.L/512);
    for (unsigned j = 0; j < 512; ++j)
        require(src[j] == Lane{result[2*j],result[2*j+1]}, "packed Stockham layout");
}

static void checkForward(const std::array<uint32_t,1024>& x,
                         const std::array<double,1024>& y, long double bound) {
    Packed packed;
    for (unsigned j = 0; j < 512; ++j)
        packed[j] = {double(int32_t(x[j])), double(int32_t(x[j+512]))};
    checkStages(packed, y.data(), 1);
    long double error = 0;
    for (unsigned k = 0; k < 512; ++k) {
        Wide exact = 0;
        for (unsigned j = 0; j < 1024; ++j)
            exact += static_cast<long double>(int32_t(x[j])) * roots[((4*k+1)*j) % 2048];
        error += 2 * std::norm(entry(y,k) - exact);
    }
    require(std::sqrt(error) <= transformTol * 1024 * bound, "forward FFT accuracy");
}

struct DotCheck {
    std::array<Wide,512> exact{};
    std::array<long double,512> magnitude{};
    Packed current{};
    unsigned terms = 0;
    void add(const std::array<double,1024>& a, const std::array<double,1024>& b) {
        ++terms;
        for (unsigned k = 0; k < 512; ++k) {
            exact[k] += entry(a,k) * entry(b,k);
            magnitude[k] += std::abs(entry(a,k)) * std::abs(entry(b,k));
            const Wide previous = current[k];
            current[k] += product({a[2*k],a[2*k+1]}, {b[2*k],b[2*k+1]});
            const long double cost = std::abs(previous) + std::abs(entry(a,k))*std::abs(entry(b,k));
            require(std::abs(Wide(current[k]) - (previous+entry(a,k)*entry(b,k))) <= dotTol * cost,
                    "complex multiply-add");
        }
    }
    void match(const std::array<double,1024>& y) const {
        for (unsigned k = 0; k < 512; ++k)
            require(Wide(current[k]) == entry(y,k), "native multiply-add layout");
    }
    void check(const std::array<double,1024>& y) const {
        match(y);
        const long double tolerance = growth(dotTol, terms);
        long double mass = 0;
        for (unsigned k = 0; k < 512; ++k) {
            require(std::abs(entry(y,k) - exact[k]) <= tolerance * magnitude[k],
                    "pointwise FFT accumulation");
            mass += std::abs(entry(y,k));
        }
        INTL_FFT_PRECOMP tables{};
        build_tables(1024, &tables);
        std::unique_ptr<void, decltype(&std::free)> allocation(tables.buf, &std::free);
        intl_fft_from(&tables, y.data(), tables.data);
        checkStages(current, tables.data, -1);
        alignas(64) std::array<uint32_t,1024> out;
        fftplvl1.execute_direct_torus32(out.data(), y.data());
        for (unsigned j = 0; j < 1024; ++j) {
            long double exactVal = 0;
            for (unsigned k = 0; k < 512; ++k)
                exactVal += (entry(y,k) * std::conj(roots[((4*k+1)*j) % 2048])).real();
            const long double result = tables.data[2*(j % 512) + j/512];
            require(std::abs(512*result - exactVal) <= transformTol * mass, "inverse FFT accuracy");
            require(std::abs(result) <= 0x1p51L, "pre-conversion magnitude");
            const int64_t nearest = std::llrint(result);
            require(out[j] == uint32_t(nearest), "FFT integer conversion");
        }
    }
};

template <class KS>
void checkSwitch(const TLWE<typename KS::domainP>& in, const TLWE<Low>& out,
                 const Key<typename KS::domainP>& high, const Key<Low>& low,
                 const SubsetKeySwitchingKey<KS>& ksk) {
    using High = typename KS::domainP;
    // Verify the exact phase identity, including signed key-table errors.
    int64_t phase = tlweSymPhase<High>(in, high) - residual(in.back(), 16);
    for (unsigned i = 0; i < Low::n; ++i)
        phase += residual(in[i], 16) * low[i];
    constexpr unsigned drop = 32 - KS::t * KS::basebit;
    for (unsigned i = Low::n; i < High::n; ++i) {
        phase += residual(in[i], drop) * int32_t(high[i]);
        const uint32_t shifted = in[i] + iksoffsetgen<KS>() + (1u << (drop - 1));
        for (unsigned j = 0; j < KS::t; ++j) {
            const unsigned kept = (j+1) * KS::basebit;
            constexpr int base = 1 << KS::basebit;
            const int digit = int((shifted >> (32 - kept)) & (base-1)) - base/2;
            if (digit == 0) continue;
            const auto& row = ksk[i-Low::n][j][std::abs(digit)-1];
            const uint16_t msg = (high[i] * std::abs(digit)) << (16 - kept);
            const int16_t err = int16_t(tlweSymPhase<Low>(row, low) - msg);
            phase -= (digit > 0 ? 1 : -1) * int64_t(err) * 65536;
        }
    }
    require(uint32_t(phase) == uint32_t(tlweSymPhase<Low>(out, low)) * 65536u,
            "subset switch phase mismatch");
}

template <class BR>
void checkAddress(const TLWE<Low>& in, const Key<Low>& low) {
    ModswitchTLWE<Low> out;
    BRModSwitch<BR, 1>(out, in);
    int64_t c = 0, change = 0, exponent = out.back();
    for (unsigned i = 0; i < Low::n; ++i) {
        const int64_t r = residual(in[i], 5);
        c += r;
        change += r * low[i];
        exponent += out[i] * low[i];
    }
    change -= c / 2 + residual(uint16_t(in.back() - c / 2), 5);
    require(uint16_t(-32 * exponent) == uint16_t(tlweSymPhase<Low>(in, low) + change),
            "corrected address phase mismatch");
}

// Coefficient order agrees with --lut 10. The four quarter-turns
// decode to true, false, false, true.
template <class High>
Polynomial<High> lookupTable() {
    Polynomial<High> lut{};
    for (unsigned i = 0; i < High::n; ++i)
        lut[i] = i < High::n/2 ? High::μ : -High::μ;
    return lut;
}

template <class High>
void checkDecisions() {
    // Exactly representable dyadics on both sides of integer, torus and
    // signed boundaries. The reference truncates the full scaled value.
    for (const int64_t num : {0LL, 1LL, 3LL, 65535LL, 65537LL, 4294967295LL,
                              4294967297LL, 8589934593LL, 25769803779LL}) {
        for (const int sign : {-1, 1}) {
            const double x = std::ldexp(double(sign * num), -33);
            require(dtot16(x) == uint16_t(sign * num / 131072), "dtot16 mismatch");
            require(dtot32(x) == uint32_t(sign * num / 2), "dtot32 mismatch");
        }
    }
    // Exercise each possible low word, including both signs of odd c and
    // the wraparound at the last tie. Only one mask is nonzero.
    TLWE<Low> in{};
    ModswitchTLWE<Low> moded;
    for (uint32_t x = 0; x < 65536; ++x) {
        in[0] = x;
        in.back() = uint16_t(3*x + 7);
        BRModSwitch<lvl01param, 1>(moded, in);
        const int64_t c = residual(x, 5);
        const uint16_t body = uint16_t(in.back() - c / 2);
        require(moded[0] == (x + 16) / 32 && moded[0] % 2048 == uint16_t(x - c) / 32,
                "mask rounding mismatch");
        require((2048 - moded.back()) % 2048 ==
                uint16_t(body - residual(body, 5)) / 32, "body rounding mismatch");
    }
    const auto table = μpolygen<High, High::μ>();
    const auto lut = lookupTable<High>();
    Polynomial<High> rotated;
    for (unsigned index = 0; index < 2048; ++index) {
        PolynomialMulByXai<High>(rotated, table, 2048 - index);
        require(rotated[0] == uint32_t(index < 1024 ? High::μ : -High::μ),
                "test vector sign mismatch");
        PolynomialMulByXai<High>(rotated, lut, 2048 - index);
        const bool value = index < 512 || index >= 1536;
        require(rotated[0] == uint32_t(value ? High::μ : -High::μ),
                "programmed table sign mismatch");
    }
    TLWE<High> out{};
    Key<High> key{};
    for (uint32_t x : {0u, 1u, 0x7fffffffu, 0x80000000u, 0xffffffffu}) {
        out.back() = x;
        require(tlweSymDecrypt<High>(out, key) == (x > 0 && x < 0x80000000u),
                "signed output mismatch");
    }
    std::cout << "65536 low words, 2048 indices for both tables and signed boundaries passed\n";
}

template <class High>
unsigned checkCMUX(const Key<High>& key) {
    // Compare one fused FFT update with negacyclic schoolbook arithmetic.
    Polynomial<High> one{};
    one[0] = 1;
    TRGSW<High> row;
    trgswSymEncrypt<High>(row, one, key);
    alignas(64) PolynomialInFD<High> maskFD, keyFD;
    alignas(64) Polynomial<High> keyPoly{};
    std::copy(key.begin(), key.end(), keyPoly.begin());
    TwistIFFT<High>(keyFD, keyPoly);
    TwistIFFT<High>(maskFD, row[0][0]);
    checkForward(keyPoly, keyFD, 1);
    checkForward(row[0][0], maskFD, 0x1p31L);
    DotCheck single;
    single.add(maskFD, keyFD);
    MulInFD<High::n>(maskFD, keyFD);
    single.check(maskFD);
    alignas(64) const auto keyRows = ApplyFFT2trgsw<High>(row);
    alignas(64) TRLWEInFD<High> combined;
    std::array<DotCheck,2> dots{};
    TRLWE<High> acc;
    for (auto& poly : acc)
        for (auto& x : poly) x = UniformTorusRandom<High>();
    for (unsigned identity : {0u, 2048u}) {
        auto copy = acc;
        CMUXFFTwithPolynomialMulByXaiMinusOne<High>(copy, keyRows, identity);
        require(copy == acc, "identity rotation changed a word");
    }
    if constexpr (std::is_same_v<High, lvl1param>) {
        // Nontrivial rotation, nonzero difference, zero digits in both columns.
        // An idle step must preserve every word, including the FFT path.
        TRLWE<High> idle{};
        idle[0][0] = 8191;
        idle[1][1023] = uint32_t(-8191);
        auto copy = idle;
        CMUXFFTwithPolynomialMulByXaiMinusOne<High>(copy, keyRows, 1371);
        require(copy == idle, "zero-digit CMUX changed a word");
    }
    auto exact = acc;
    constexpr unsigned shift = 1371;
    for (unsigned k = 0; k < 2; ++k) {
        Polynomial<High> diff;
        PolynomialMulByXaiMinusOne<High>(diff, acc[k], shift);
        DecomposedPolynomial<High> digits;
        Decomposition<High>(digits, diff);
        if (k == 0) {
            DecomposedNoncePolynomial<High> nonce;
            NonceDecomposition<High>(nonce, diff);
            require(nonce == digits, "mask and body decompositions disagree");
        }
        for (unsigned j = 0; j < High::l; ++j) {
            alignas(64) PolynomialInFD<High> d;
            TwistIFFT<High>(d, digits[j]);
            checkForward(digits[j], d, High::Bg/2);
            const unsigned r = k*High::l+j;
            for (unsigned b = 0; b < 2; ++b) {
                checkForward(row[r][b], keyRows[r][b], 0x1p31L);
                dots[b].add(d, keyRows[r][b]);
            }
            if (r == 0) MulInFD_Multi<High::n,2>(combined, d, keyRows[r]);
            else FMAInFD_Multi<High::n,2>(combined, d, keyRows[r]);
            for (unsigned b = 0; b < 2; ++b) dots[b].match(combined[b]);
        }
        for (unsigned i = 0; i < High::n; ++i) {
            uint32_t represented = 0;
            for (unsigned j = 0; j < High::l; ++j) {
                const int32_t d = int32_t(digits[j][i]);
                constexpr int half = High::Bg/2;
                require(-half <= d && d < half, "gadget digit outside signed range");
                represented += uint32_t(d) << (32 - (j+1)*High::Bgbit);
                for (unsigned b = 0; b < 2; ++b)
                    for (unsigned h = 0; h < High::n; ++h) {
                        const uint32_t v = digits[j][i] * row[k*High::l+j][b][h];
                        exact[b][(i+h)%High::n] += i+h < High::n ? v : -v;
                    }
            }
            require(int32_t(diff[i] - represented) ==
                    residual(diff[i], 32 - High::l*High::Bgbit), "gadget rounding mismatch");
        }
    }
    for (unsigned b = 0; b < 2; ++b) dots[b].check(combined[b]);
    CMUXFFTwithPolynomialMulByXaiMinusOne<High>(acc, keyRows, shift);
    unsigned worst = 0;
    for (unsigned b = 0; b < 2; ++b)
        for (unsigned i = 0; i < High::n; ++i)
            worst = std::max(worst, unsigned(std::abs(int64_t(int32_t(acc[b][i] - exact[b][i])))));
    require(worst <= 1, "observed more than one backend unit per component");
    if constexpr (std::is_same_v<High, lvl1param>) {
        // Compare the next mask difference with the exact convolution.
        // The proof allows two component errors of at most 17 each.
        for (unsigned next : {1u, 1023u, 1024u, 1371u, 2047u, 2048u}) {
            Polynomial<High> actual, ideal;
            PolynomialMulByXaiMinusOne<High>(actual, acc[0], next);
            PolynomialMulByXaiMinusOne<High>(ideal, exact[0], next);
            for (unsigned i = 0; i < High::n; ++i)
                require(std::abs(int64_t(int32_t(actual[i] - ideal[i]))) <= 34,
                        "next mask difference exceeds two component allowances");
        }
    }
    return worst;
}

// Signed indices implement the antiperiodic extension of a polynomial.
template <class High>
uint32_t at(const Polynomial<High>& p, int j) {
    const unsigned i = unsigned(j) % (2 * High::n);
    return i < High::n ? p[i] : -p[i - High::n];
}

template <class High>
uint32_t phaseAt(const TRLWE<High>& c, const Key<High>& key, int j) {
    uint32_t result = at<High>(c[1], j);
    for (int i = 0; i < int(High::n); ++i)
        result -= key[i] * at<High>(c[0], j-i);
    return result;
}

// Recompute the FFT product used in key generation and compare with
// schoolbook convolution, after removing the known gadget entry.
// The difference is charged separately from the Gaussian sample.
template <class High>
Polynomial<High> rowError(TRLWE<High> row, const Key<High>& key,
                          unsigned component, unsigned level, bool selected,
                          Polynomial<High>& generation, unsigned& worst) {
    if (selected) row[component][0] -= 1u << (32 - (level+1)*High::Bgbit);
    Polynomial<High> keyPoly{};
    std::copy(key.begin(), key.end(), keyPoly.begin());
    PolyMul<High>(generation, row[0], keyPoly);
    std::array<uint32_t, 2*High::n> product{};
    for (unsigned i = 0; i < High::n; ++i)
        if (key[i] != 0)
            for (unsigned j = 0; j < High::n; ++j)
                product[i+j] += key[i] * row[0][j];
    for (unsigned i = 0; i < High::n; ++i) {
        row[1][i] -= generation[i];
        generation[i] -= product[i] - product[i+High::n];
        worst = std::max(worst, unsigned(std::abs(int64_t(int32_t(generation[i])))));
    }
    require(worst <= 1, "key-generation component allowance exceeded");
    return row[1];
}

struct RotationErrors {
    uint64_t digitEnergy = 0;
    uint64_t maxMaskEnergy = 0;
    uint64_t maxBodyEnergy = 0;
    uint64_t projectedSquares = 0;
    uint64_t projectedAbs = 0;
    int64_t signedMask = 0;
    int64_t signedBody = 0;
    unsigned key = 0;
    unsigned cmuxPhase = 0;
    unsigned combined = 0;
};

// Follow a full RotationTrace, generating each raw key element before FFT
// conversion. Compare the replayed trace with TFHEpp's normal entry point.
template <class BR>
RotationErrors checkRotation(const TLWE<Low>& in, const Key<Low>& low,
                       const Key<typename BR::targetP>& high, BootstrappingKeyFFT<BR>& bk) {
    using High = typename BR::targetP;
    ModswitchTLWE<Low> angles;
    BRModSwitch<BR, 1>(angles, in);
    int target = 0;
    for (unsigned i = 0; i < Low::n; ++i)
        target -= low[i] * angles[i];
    TRLWE<High> acc{};
    const auto table = μpolygen<High, High::μ>();
    PolynomialMulByXai<High>(acc[1], table, angles.back());
    uint32_t predicted = at<High>(table, target - angles.back());
    require(phaseAt<High>(acc, high, target) == predicted, "initial phase mismatch");
    RotationErrors errors;
    for (unsigned i = 0; i < Low::n; ++i) {
        Polynomial<High> bit{};
        bit[0] = low[i];
        TRGSW<High> raw;
        trgswSymEncrypt<High>(raw, bit, high);
        ApplyFFT2trgsw<High>(bk[i][0], raw);
        if (angles[i] == 0) continue;
        target += low[i] * angles[i];
        TRLWE<High> diff, represented{};
        uint32_t noise = 0, generation = 0;
        for (unsigned b = 0; b < 2; ++b) {
            PolynomialMulByXaiMinusOne<High>(diff[b], acc[b], angles[i]);
            DecomposedPolynomial<High> digits;
            Decomposition<High>(digits, diff[b]);
            for (unsigned l = 0; l < High::l; ++l) {
                Polynomial<High> bias{};
                const auto error = rowError<High>(raw[b*High::l+l], high, b, l,
                                                  low[i], bias, errors.key);
                uint64_t energy = 0;
                for (int k = 0; k < int(High::n); ++k) {
                    if constexpr (std::is_same_v<BR,lvl01param>) {
                        const int64_t digit = int32_t(digits[l][k]);
                        energy += uint64_t(digit * digit);
                    }
                    noise += digits[l][k] * at<High>(error, target-k);
                    generation += digits[l][k] * at<High>(bias, target-k);
                    represented[b][k] += digits[l][k] << (32 - (l+1)*High::Bgbit);
                }
                if constexpr (std::is_same_v<BR,lvl01param>) {
                    errors.digitEnergy += energy;
                    if (b == 0)
                        errors.maxMaskEnergy = std::max(errors.maxMaskEnergy, energy);
                    else
                        errors.maxBodyEnergy = std::max(errors.maxBodyEnergy, energy);
                }
            }
        }
        const uint32_t old = phaseAt<High>(acc, high, target);
        const uint32_t move = low[i] * phaseAt<High>(diff, high, target);
        require(old + move == predicted, "selected coefficient mismatch");
        const uint32_t expanded = low[i] * phaseAt<High>(represented, high, target);
        CMUXwithPolynomialMulByXaiMinusOne<BR>(acc, bk[i], angles[i]);
        const uint32_t updated = phaseAt<High>(acc, high, target);
        const uint32_t backend = updated - (old + expanded + noise);
        const auto magnitude = [](uint32_t x) { return unsigned(std::abs(int64_t(int32_t(x)))); };
        if constexpr (std::is_same_v<BR,lvl01param>) {
            // The signed projection is the change due to gadget rounding alone.
            // Round the stored coefficient before applying the negacyclic sign.
            // Negation and ties-up rounding do not commute at half steps.
            auto term = [&](unsigned b, int offset) {
                const unsigned index = unsigned(offset) % 2048;
                const auto r = residual(diff[b][index % 1024], 14);
                return index < 1024 ? r : -r;
            };
            int64_t maskSum = 0, diagonal = 0;
            for (int j = 0; j < 1024; ++j) {
                const int64_t m = int64_t(low[i]) * int32_t(high[j]) * term(0, target-j);
                require(i != 0 || m == 0, "nonzero first mask contribution");
                require(std::abs(m) <= 8192, "stock mask field out of range");
                maskSum += m;
                diagonal += m*m;
            }
            const int64_t body = -int64_t(low[i]) * term(1, target);
            errors.signedMask += maskSum;
            errors.signedBody += body;
            const int64_t signedProjection = maskSum + body;
            require(signedProjection == int32_t(expanded - move), "signed projection mismatch");
            require(diagonal <= 1024LL * 8192 * 8192, "mask diagonal out of range");
            require(32 * signedProjection * signedProjection <=
                    33 * maskSum * maskSum + 1056 * body * body, "body allowance exceeded");
            const uint64_t z = magnitude(expanded - move);
            require(z <= 1025 * 8192, "stock projected residual out of range");
            errors.projectedSquares += z*z;
            errors.projectedAbs += z;
        }
        errors.cmuxPhase = std::max(errors.cmuxPhase, magnitude(backend - generation));
        errors.combined = std::max(errors.combined, magnitude(backend));
        require(errors.cmuxPhase <= 1025, "CMUX backend phase allowance exceeded");
        constexpr unsigned keyCost = 2 * High::l * High::n * (High::Bg/2);
        require(magnitude(generation) <= keyCost, "weighted key error exceeded");
        require(errors.combined <= 1025 + keyCost, "combined phase allowance exceeded");
        predicted += (expanded - move) + noise + backend;
    }
    TLWE<High> out, replay;
    SampleExtractIndex<High>(replay, acc, 0);
    GateBootstrappingTLWE2TLWE<BR>(out, in, bk, table);
    require(target == 0 && replay == out && predicted == tlweSymPhase<High>(out, high),
            "extracted phase mismatch");
    return errors;
}

// EvalIdentityKeySwitch dispatches to subset switching only for the
// stock level-1 type. For overrides call the same primitives explicitly.
template <class KS, class BR>
void checkGates(const Key<typename BR::targetP>& high,
                const std::shared_ptr<SubsetKeySwitchingKey<KS>>& ksk,
                const std::shared_ptr<BootstrappingKeyFFT<BR>>& bk) {
    using High = typename BR::targetP;
    using Cipher = TLWE<High>;
    using Stock = TLWE<lvl1param>;
    struct Gate {
        int a, b, offset;
        bool (*truth)(bool, bool);
        void (*apply)(Stock&, const Stock&, const Stock&, const EvalKey&);
    };
    const Gate gates[] = {
        {-1,-1, 1, [](bool a, bool b){return !(a && b);}, HomNAND<lvl10param,lvl01param>},
        {-1,-1,-1, [](bool a, bool b){return !(a || b);}, HomNOR<lvl10param,lvl01param>},
        {-2,-2,-2, [](bool a, bool b){return a == b;}, HomXNOR<lvl10param,lvl01param>},
        { 1, 1,-1, [](bool a, bool b){return a && b;}, HomAND<lvl10param,lvl01param>},
        { 1, 1, 1, [](bool a, bool b){return a || b;}, HomOR<lvl10param,lvl01param>},
        { 2, 2, 2, [](bool a, bool b){return a != b;}, HomXOR<lvl10param,lvl01param>},
        {-1, 1,-1, [](bool a, bool b){return !a && b;}, HomANDNY<lvl10param,lvl01param>},
        { 1,-1,-1, [](bool a, bool b){return a && !b;}, HomANDYN<lvl10param,lvl01param>},
        {-1, 1, 1, [](bool a, bool b){return !a || b;}, HomORNY<lvl10param,lvl01param>},
        { 1,-1, 1, [](bool a, bool b){return a || !b;}, HomORYN<lvl10param,lvl01param>},
    };
    EvalKey ek;
    if constexpr (std::is_same_v<KS,lvl10param>) {
        ek.get<SubsetKeySwitchingKey<KS>>() = ksk;
        ek.get<BootstrappingKeyFFT<BR>>() = bk;
    }
    uint32_t maxDistance = 0;
    for (bool a : {false,true}) for (bool b : {false,true}) {
        Cipher x, y, input, out;
        tlweSymEncrypt<High>(x, a ? High::μ : -High::μ, high);
        tlweSymEncrypt<High>(y, b ? High::μ : -High::μ, high);
        for (const auto& gate : gates) {
            for (size_t i = 0; i < input.size(); ++i) input[i] = gate.a*x[i] + gate.b*y[i];
            input.back() += gate.offset * High::μ;
            const uint32_t phase = gate.a * tlweSymPhase<High>(x, high) +
                                   gate.b * tlweSymPhase<High>(y, high) + gate.offset * High::μ;
            require(tlweSymPhase<High>(input, high) == phase, "affine gate phase mismatch");
            TLWE<Low> switched;
            SubsetIdentityKeySwitch<KS>(switched, input, *ksk);
            GateBootstrappingTLWE2TLWE<BR>(out, switched, *bk, μpolygen<High,High::μ>());
            require(tlweSymDecrypt<High>(out, high) == gate.truth(a,b), "gate result mismatch");
            if constexpr (std::is_same_v<KS,lvl10param>) {
                Stock actual;
                gate.apply(actual, x, y, ek);
                require(actual == out, "HomGate path differs from signed combination");
                const uint32_t target = gate.truth(a,b) ? High::μ : -High::μ;
                const uint32_t delta = tlweSymPhase<High>(actual, high) - target;
                const uint32_t distance = std::min(delta, uint32_t(0)-delta);
                require(uint64_t(distance)*44 < (uint64_t(1) << 32),
                        "stock gate output outside the 1/44 fixture radius");
                maxDistance = std::max(maxDistance, distance);

                // XOR and XNOR have even combined words. Translating the
                // first operand alone still reaches every low five-bit field.
                if (std::abs(gate.a) == 2)
                    for (uint32_t w : input)
                        require((w & 1u) == 0, "doubled gate produced an odd word");
                for (uint32_t k = 0; k < 32; ++k) {
                    auto shifted = x;
                    for (unsigned j = 0; j < Low::n; ++j) {
                        const uint32_t move = uint32_t(65536 / gate.a) * ((k+j) % 32);
                        shifted[j] += move;
                        shifted.back() += high[j] * move;
                    }
                    require(tlweSymPhase<High>(shifted, high) == tlweSymPhase<High>(x, high),
                            "first operand translation changed its phase");
                    for (size_t j = 0; j < input.size(); ++j)
                        input[j] = gate.a*shifted[j] + gate.b*y[j];
                    input.back() += gate.offset * High::μ;
                    TLWE<Low> translated;
                    SubsetIdentityKeySwitch<KS>(translated, input, *ksk);
                    for (unsigned j = 0; j < Low::n; ++j)
                        require(translated[j] == uint16_t(switched[j] + ((k+j) % 32)),
                                "signed gate prefix lost a low field translation");
                }
            }
        }
    }
    if constexpr (std::is_same_v<KS,lvl10param>)
        std::cout << "40 stock gate cases within 1/44, max distance " << maxDistance
                  << " words, all low field translations passed\n";
}

template <class KS, class BR>
void exercise() {
    using High = typename BR::targetP;
    static_assert(sizeof(SubsetKeySwitchingKey<KS>) ==
                  (High::n - Low::n) * KS::t * (1u << (KS::basebit-1)) * (Low::n+1) * 2);
    static_assert(sizeof(BootstrappingKeyFFT<BR>) == Low::n * 2 * High::l * 2 * High::n * 8);
    Key<Low> low;
    Key<High> high;
    keyGen<Low>(low);
    keyGen<High>(high);
    std::copy(low.begin(), low.end(), high.begin());
    const unsigned worst = checkCMUX<High>(high);
    auto ksk = std::make_shared<SubsetKeySwitchingKey<KS>>();
    auto bk = std::make_shared<BootstrappingKeyFFT<BR>>();
    subikskgen<KS>(*ksk, high);
    bkfftgen<BR>(*bk, low, high);
    constexpr unsigned tests = 32;
    TLWE<Low> switched;
    for (unsigned i = 0; i < tests; ++i) {
        TLWE<High> in, out;
        const bool bit = i % 2;
        tlweSymEncrypt<High>(in, bit ? High::μ : -High::μ, high);
        SubsetIdentityKeySwitch<KS>(switched, in, *ksk);
        checkSwitch<KS>(in, switched, high, low, *ksk);
        if constexpr (std::is_same_v<BR, lvl01param>) {
            // Across the 32 fixtures every prefix coordinate traverses every
            // translation of its discarded field. Keep the input phase fixed.
            auto moved = in;
            for (unsigned j = 0; j < Low::n; ++j) {
                const uint32_t delta = uint32_t(i + j - 16u) << 16;
                moved[j] += delta;
                moved.back() += high[j] * delta;
            }
            TLWE<Low> movedLow;
            SubsetIdentityKeySwitch<KS>(movedLow, moved, *ksk);
            for (unsigned j = 0; j < Low::n; ++j)
                require(movedLow[j] == uint16_t(switched[j] + i + j - 16u),
                        "shared-prefix translation lost in subset switch");
        }
        checkAddress<BR>(switched, low);
        GateBootstrappingTLWE2TLWE<BR>(out, switched, *bk, μpolygen<High, High::μ>());
        require(tlweSymDecrypt<High>(out, high) == bit, "wrong bootstrap output");
    }
    const auto errors = checkRotation<BR>(switched, low, high, *bk);
    if constexpr (std::is_same_v<BR,lvl01param>) {
        unsigned lowAbs = 0;
        for (unsigned i = 0; i < Low::n; ++i)
            lowAbs += std::abs(residual(switched[i], 5));
        require(lowAbs <= 8192, "stock fixture failed the fixed-mask check");
        // A single trace checks signs and units. Lean proves the distributional bounds.
        require(std::abs(errors.signedBody) <= 630LL * 8192, "stock body allowance exceeded");
        require(errors.maxMaskEnergy <= 512000, "stock fixture exceeds mask row energy cap");
        require(errors.maxBodyEnergy <= 512000, "stock fixture exceeds body row energy cap");
        require(errors.digitEnergy <= 1935360000ULL, "stock fixture exceeds total energy cap");
        std::cout << "Stock fixture maximum mask row energy " << errors.maxMaskEnergy
                  << ", maximum body row energy " << errors.maxBodyEnergy
                  << ", total digit energy " << errors.digitEnergy << '\n';
        std::cout << "Stock fixture mask sum " << lowAbs
                  << ", signed mask sum in turns " << std::ldexp(double(errors.signedMask), -32)
                  << ", signed body sum in turns " << std::ldexp(double(errors.signedBody), -32)
                  << ", projected absolute sum in turns " << std::ldexp(double(errors.projectedAbs), -32)
                  << ", projected sum of squares " << std::ldexp(double(errors.projectedSquares), -64)
                  << '\n';
    }
    const auto lut = lookupTable<High>();
    if constexpr (std::is_same_v<KS,pbs40::RefreshKS>) {
        // Force the two most extreme admitted deviations from each center.
        // These are fixed inputs, with no additional encryption error.
        constexpr int32_t edge = ((uint64_t(1) << 32) - 1) / 90;
        for (uint32_t i = 0; i < 4; ++i) for (int32_t e : {-edge, edge}) {
            TLWE<High> in, out;
            tlweSymEncrypt<High>(in, 0, high);
            const uint32_t center = (2*i+1) * uint32_t(High::μ);
            in.back() += center + e - tlweSymPhase<High>(in, high);
            require(tlweSymPhase<High>(in, high) == center + e, "input edge mismatch");
            pbs40::renew(out, in, *ksk, *bk, lut);
            const uint32_t expected = (i == 0 || i == 3) ? High::μ : -High::μ;
            const int64_t delta = int32_t(tlweSymPhase<High>(out, high) - expected);
            require(std::abs(delta) <= edge, "output exceeds 1/90 tolerance");
        }
        std::cout << "8 additional edge checks within 1/90 passed\n";
    }
    for (uint32_t i = 0; i < 4; ++i) {
        TLWE<High> in, out;
        tlweSymEncrypt<High>(in, (2*i + 1) * uint32_t(High::μ), high);
        SubsetIdentityKeySwitch<KS>(switched, in, *ksk);
        checkSwitch<KS>(in, switched, high, low, *ksk);
        checkAddress<BR>(switched, low);
        GateBootstrappingTLWE2TLWE<BR>(out, switched, *bk, lut);
        if constexpr (std::is_same_v<KS,pbs40::KS>) {
            TLWE<High> adapted;
            pbs40::evaluate(adapted, in, *ksk, *bk, lut);
            require(adapted == out, "parameter adapter mismatch");
        }
        require(tlweSymDecrypt<High>(out, high) == (i == 0 || i == 3),
                "wrong programmed output");
    }
    checkGates<KS,BR>(high, ksk, bk);
    if constexpr (std::is_same_v<KS,pbs40::SequenceKS>) {
        // Same register in both argument positions. NAND then negates it.
        // Generate fresh tables for each step and check the full tolerance.
        constexpr int32_t edge = ((uint64_t(1) << 32) - 1) / 115;
        TLWE<High> reg, input;
        tlweSymEncrypt<High>(reg, 0, high);
        reg.back() += uint32_t(High::μ) + edge - tlweSymPhase<High>(reg, high);
        bool expected = true;
        for (unsigned j = 0; j < 3; ++j) {
            subikskgen<KS>(*ksk, high);
            bkfftgen<BR>(*bk, low, high);
            for (size_t i = 0; i < input.size(); ++i) input[i] = 0u - reg[i] - reg[i];
            input.back() += High::μ;
            SubsetIdentityKeySwitch<KS>(switched, input, *ksk);
            GateBootstrappingTLWE2TLWE<BR>(reg, switched, *bk, μpolygen<High, High::μ>());
            expected = !expected;
            const uint32_t center = expected ? High::μ : -High::μ;
            const int64_t delta = int32_t(tlweSymPhase<High>(reg, high) - center);
            require(std::abs(delta) <= edge, "NAND output exceeds 1/115 tolerance");
        }
        std::cout << "3 dependent NAND steps with separate tables within 1/115 passed\n";
    }
    std::cout << "t=" << KS::t << ", basebit=" << KS::basebit
              << ", l=" << High::l << ", g=" << High::Bgbit
              << ", key bytes " << sizeof(*ksk) << " and " << sizeof(*bk) << ", " << tests
              << " refresh, 4 programmed PBS and 40 gate checks passed, sampled Stockham and DFT bounds passed"
              << ", sampled CMUX max component error " << worst
              << ", max key generation error " << errors.key
              << ", max CMUX phase error " << errors.cmuxPhase
              << ", max combined phase error " << errors.combined << '\n';
}

int main(int argc, char **argv) {
    checkEnvironment();
    checkLayout();
    checkConversion();
    if (argc == 2 && std::string_view(argv[1]) == "--twiddles") {
        exportTable();
        return 0;
    }
    require(argc == 1, "unknown argument");
#ifdef USE_BLAKE3
    // Public, deterministic test fixture. Never use these test keys in production.
    generator = BLAKE3PRNG::BLAKE3PRNG<uint64_t>(std::array<uint8_t, 32>{});
#endif
    checkDecisions<lvl1param>();
    exercise<lvl10param, lvl01param>();
    using FFT44 = pbs40::Level<4,6>;
    using FFT43 = pbs40::Level<5,5>;
    exercise<pbs40::Switch<FFT44>, pbs40::Bootstrap<FFT44>>();
    exercise<pbs40::Switch<FFT43>, pbs40::Bootstrap<FFT43>>();
    exercise<pbs40::KS, pbs40::BR>();
    exercise<pbs40::RefreshKS, pbs40::RefreshBR>();
    exercise<pbs40::SequenceKS, pbs40::SequenceBR>();
}

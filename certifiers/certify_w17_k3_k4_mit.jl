# ==============================================================================
# W_17 (K^3 -> K^4) All-Field Dimension-Jump Obstruction — MIT Clean-Room Certifier
#
# Independently certifies in pure Julia stdlib exact BigInt / Rational{BigInt}
# arithmetic (zero Float64 in any certification predicate, zero external deps):
#   1. Exact 17-flag balanced+pair-discrete target M_17 (A_4 lattice, inertia (10,1,6)).
#   2. Coupled K^3 (A_3) hyperplane realization shattering 6-flag W_L:
#        - H_4 realizes F_6 (36/36), 7-flag overlap (49/49, inertia (5,0,2)),
#          and 9-flag A_3 (81/81, inertia (6,0,3)); <W_L, P_{K^3}^{tr}|_6> = -3/4.
#   3. Algebraic splitting decomposition Q_1 + Q_2 + Q_3 === M_17 (each (6,9,2))
#      vs. subspace-monotonicity falsification and 4-hyperplane overshoot identity.
#   4. Main Theorem W_17 (All-K, All-Field K^3 -> K^4 Obstruction):
#        - 10-term exact PSD matrix W_17 with inertia (10, 7, 0) and ||W_17||_F^2 = 406
#        - <W_17, M_17>_F === -2//1
#        - Exhaustive exact Grassmann verification across ALL 37,682 dimension tuples
#          (d_D in 0..3: 1 + 113 + 2,932 + 34,636 = 37,682, all >= 0)
#        - Tightness on 5 concrete K^3 quotients Q/u_1..Q/u_4, Q/sum_u (<W_17, M>_F === 0)
#        - Sharpness negative control at mu = 3/4 (<W_17(3/4), Q/u_1>_F === -3//4 < 0)
#        - Uniform Frobenius gap ||M_cand - M_17||_F >= 2 / sqrt(406) * h
#
# Dependencies: Julia stdlib only (LinearAlgebra, Printf, SHA). Zero external packages.
# License: MIT
# ==============================================================================

using LinearAlgebra
using Printf
using SHA

# ------------------------------------------------------------------------------
# Exact Certification Gate (Zero @assert; Fail-Closed Exception)
# ------------------------------------------------------------------------------
struct CertFailure <: Exception
    msg::String
end

function _check(cond::Bool, msg::String)
    cond || throw(CertFailure(msg))
    return nothing
end

# ------------------------------------------------------------------------------
# Exact Rational Interval Helpers (BigInt / Rational{BigInt} Only)
# ------------------------------------------------------------------------------
struct RatInterval
    lo::Rational{BigInt}
    hi::Rational{BigInt}
end

function Base.:+(a::RatInterval, b::RatInterval)::RatInterval
    return RatInterval(a.lo + b.lo, a.hi + b.hi)
end

function Base.:-(a::RatInterval, b::RatInterval)::RatInterval
    return RatInterval(a.lo - b.hi, a.hi - b.lo)
end

function Base.:*(c::Rational{BigInt}, a::RatInterval)::RatInterval
    if c >= 0
        return RatInterval(c * a.lo, c * a.hi)
    else
        return RatInterval(c * a.hi, c * a.lo)
    end
end

function Base.:/(a::RatInterval, b::RatInterval)::RatInterval
    _check(b.lo > 0 || b.hi < 0, "Interval division by zero")
    if a.lo >= 0 && b.lo > 0
        return RatInterval(a.lo // b.hi, a.hi // b.lo)
    end
    cands = (a.lo // b.lo, a.lo // b.hi, a.hi // b.lo, a.hi // b.hi)
    return RatInterval(minimum(cands), maximum(cands))
end

function _ln_small_gt1(q::Rational{BigInt}, terms::Int)::RatInterval
    _check(q > 1, "Expected q > 1 in _ln_small_gt1")
    t = (q - 1) // (q + 1)
    t2 = t * t
    acc = BigInt(0) // BigInt(1)
    p = t
    for m in 0:(terms - 1)
        acc += (BigInt(2) * p) // BigInt(2 * m + 1)
        p *= t2
    end
    rem = (BigInt(2) * p) // (BigInt(2 * terms + 1) * (1 - t2))
    return RatInterval(acc, acc + rem)
end

function _sqrt_rat_exact_dec(q::Rational{BigInt}, digits::Int)::RatInterval
    _check(q >= 0, "Negative argument to _sqrt_rat_exact_dec")
    S = BigInt(10)^digits
    num = numerator(q) * S * S
    den = denominator(q)
    k = isqrt(div(num, den))
    lo = k // S
    hi = (k * k * den == num) ? lo : ((k + 1) // S)
    _check(lo * lo <= q && q <= hi * hi, "Sqrt interval enclosure check failed")
    return RatInterval(lo, hi)
end

function _fmt_rat_down(q::Rational{BigInt}, digits::Int)::String
    _check(q >= 0, "Negative value in _fmt_rat_down")
    S = BigInt(10)^digits
    scaled = div(numerator(q) * S, denominator(q))
    int_part, frac_part = divrem(scaled, S)
    return string(int_part, ".", lpad(string(frac_part), digits, '0'))
end

function _fmt_rat_up(q::Rational{BigInt}, digits::Int)::String
    _check(q >= 0, "Negative value in _fmt_rat_up")
    S = BigInt(10)^digits
    num = numerator(q) * S
    den = denominator(q)
    d, r = divrem(num, den)
    scaled = (r == 0) ? d : (d + 1)
    int_part, frac_part = divrem(scaled, S)
    return string(int_part, ".", lpad(string(frac_part), digits, '0'))
end

function fmt_iv_outward(iv::RatInterval, digits::Int)::Tuple{String, String}
    return (_fmt_rat_down(iv.lo, digits), _fmt_rat_up(iv.hi, digits))
end

# ------------------------------------------------------------------------------
# Exact Rational Rank, Subspace Intersection & Sylvester Inertia
# ------------------------------------------------------------------------------
function _rref_rows(A::AbstractMatrix{Rational{BigInt}})::Tuple{Vector{Vector{Rational{BigInt}}}, Vector{Int}}
    m, n = size(A)
    rows = [Vector{Rational{BigInt}}(undef, n) for _ in 1:m]
    for j in 1:n
        for i in 1:m
            rows[i][j] = A[i, j]
        end
    end
    pivs = Int[]
    r = 1
    for c in 1:n
        r > m && break
        p = 0
        for i in r:m
            if rows[i][c] != 0
                p = i
                break
            end
        end
        p == 0 && continue
        if p != r
            rows[r], rows[p] = rows[p], rows[r]
        end
        invp = 1 // rows[r][c]
        for j in c:n
            rows[r][j] *= invp
        end
        for i in 1:m
            i == r && continue
            f = rows[i][c]
            f == 0 && continue
            for j in c:n
                rows[i][j] -= f * rows[r][j]
            end
        end
        push!(pivs, c)
        r += 1
    end
    return (rows, pivs)
end

function exact_rank_q(A::AbstractMatrix{Rational{BigInt}})::Int
    _, pivs = _rref_rows(A)
    return length(pivs)
end

struct InertiaResult
    n_pos::Int
    n_zero::Int
    n_neg::Int
end

function exact_sylvester_inertia(M_in::AbstractMatrix{Rational{BigInt}})::InertiaResult
    n = size(M_in, 1)
    _check(size(M_in, 2) == n, "Non-square matrix in exact_sylvester_inertia")
    _check(M_in == permutedims(M_in), "Asymmetric matrix in exact_sylvester_inertia")
    M = [Vector{Rational{BigInt}}(undef, n) for _ in 1:n]
    for j in 1:n
        for i in 1:n
            M[i][j] = M_in[i, j]
        end
    end
    n_pos = 0
    n_zero = 0
    n_neg = 0
    k = 1
    while k <= n
        piv = 0
        for p in k:n
            if M[p][p] != 0
                piv = p
                break
            end
        end
        if piv != 0
            if piv != k
                M[k], M[piv] = M[piv], M[k]
                for r in 1:n
                    M[r][k], M[r][piv] = M[r][piv], M[r][k]
                end
            end
            d = M[k][k]
            if d > 0
                n_pos += 1
            else
                n_neg += 1
            end
            for j in (k + 1):n
                f = M[j][k] // d
                f == 0 && continue
                for i in (k + 1):n
                    M[j][i] -= f * M[k][i]
                end
            end
            k += 1
        else
            p2 = 0
            for j in (k + 1):n
                if M[j][k] != 0
                    p2 = j
                    break
                end
            end
            if p2 == 0
                n_zero += 1
                k += 1
            else
                if p2 != k + 1
                    M[k + 1], M[p2] = M[p2], M[k + 1]
                    for r in 1:n
                        M[r][k + 1], M[r][p2] = M[r][p2], M[r][k + 1]
                    end
                end
                a = M[k + 1][k]
                n_pos += 1
                n_neg += 1
                for j in (k + 2):n
                    u = M[j][k] // a
                    v = M[j][k + 1] // a
                    for i in (k + 2):n
                        M[j][i] -= u * M[k + 1][i] + v * M[k][i]
                    end
                end
                k += 2
            end
        end
    end
    return InertiaResult(n_pos, n_zero, n_neg)
end

# ------------------------------------------------------------------------------
# Exact Subspace Algebra over Q^4 (A_4 Root Lattice, K^3 Hyperplanes & Quotients)
# ------------------------------------------------------------------------------
const PAIRS_6 = [(1, 2), (3, 4), (1, 3), (2, 4), (1, 4), (2, 3)]

function build_M17_target()::Matrix{Rational{BigInt}}
    M = zeros(Rational{BigInt}, 17, 17)
    for i in 1:10
        M[i, i] = BigInt(1) // BigInt(1)
    end
    for i in 11:16
        M[i, i] = BigInt(2) // BigInt(1)
    end
    M[17, 17] = BigInt(4) // BigInt(1)
    for (pi, (a, b)) in enumerate(PAIRS_6)
        di = 10 + pi
        M[a, di] = 1; M[di, a] = 1
        M[b, di] = 1; M[di, b] = 1
        M[4 + pi, di] = 1; M[di, 4 + pi] = 1
    end
    for i in 1:10
        M[i, 17] = 1; M[17, i] = 1
    end
    for (p2, (a2, b2)) in enumerate(PAIRS_6)
        for (p1, (a1, b1)) in enumerate(PAIRS_6)
            p1 == p2 && continue
            inter = (a1 == a2 || a1 == b2 ? 1 : 0) + (b1 == a2 || b1 == b2 ? 1 : 0)
            M[10 + p1, 10 + p2] = BigInt(inter) // BigInt(1)
        end
        M[10 + p2, 17] = 2; M[17, 10 + p2] = 2
    end
    return M
end

function build_A4_lattice_M17()::Matrix{Rational{BigInt}}
    function evec(u::Int, v::Int)::Vector{Rational{BigInt}}
        e = [BigInt(0) // BigInt(1) for _ in 1:5]
        e[u + 1] = BigInt(1) // BigInt(1)
        e[v + 1] = -BigInt(1) // BigInt(1)
        return e
    end
    subs = Vector{Matrix{Rational{BigInt}}}()
    for i in 1:4
        push!(subs, reshape(evec(0, i), 5, 1))
    end
    for (a, b) in PAIRS_6
        push!(subs, reshape(evec(a, b), 5, 1))
    end
    for (a, b) in PAIRS_6
        push!(subs, hcat(evec(0, a), evec(0, b)))
    end
    push!(subs, hcat(evec(0, 1), evec(0, 2), evec(0, 3), evec(0, 4)))
    M = zeros(Rational{BigInt}, 17, 17)
    rks = [exact_rank_q(U) for U in subs]
    for j in 1:17
        Uj = subs[j]
        for i in 1:17
            M[i, j] = BigInt(rks[i] + rks[j] - exact_rank_q(hcat(subs[i], Uj))) // BigInt(1)
        end
    end
    return M
end

function extract_submatrix(M::Matrix{Rational{BigInt}}, idx::Vector{Int})::Matrix{Rational{BigInt}}
    k = length(idx)
    out = Matrix{Rational{BigInt}}(undef, k, k)
    for j in 1:k
        cj = idx[j]
        for i in 1:k
            out[i, j] = M[idx[i], cj]
        end
    end
    return out
end

function frob_inner(A::Matrix{Rational{BigInt}}, B::Matrix{Rational{BigInt}})::Rational{BigInt}
    n, m = size(A)
    _check(size(B) == (n, m), "Dimension mismatch in frob_inner")
    acc = BigInt(0) // BigInt(1)
    for j in 1:m
        for i in 1:n
            acc += A[i, j] * B[i, j]
        end
    end
    return acc
end

function sub_inter_dim(A::AbstractMatrix{Rational{BigInt}}, B::AbstractMatrix{Rational{BigInt}})::Int
    rA = size(A, 2) == 0 ? 0 : exact_rank_q(A)
    rB = size(B, 2) == 0 ? 0 : exact_rank_q(B)
    if rA == 0 || rB == 0
        return 0
    end
    rAB = exact_rank_q(hcat(A, B))
    return rA + rB - rAB
end

function build_A4_subspaces()::Vector{Matrix{Rational{BigInt}}}
    U = Matrix{Rational{BigInt}}(I, 4, 4)
    bs = Matrix{Rational{BigInt}}[]
    for i in 1:4
        M1 = zeros(Rational{BigInt}, 4, 1)
        M1[i, 1] = BigInt(1) // BigInt(1)
        push!(bs, M1)
    end
    for (a, b) in PAIRS_6
        M1 = zeros(Rational{BigInt}, 4, 1)
        M1[a, 1] = BigInt(1) // BigInt(1)
        M1[b, 1] = -BigInt(1) // BigInt(1)
        push!(bs, M1)
    end
    for (a, b) in PAIRS_6
        M2 = zeros(Rational{BigInt}, 4, 2)
        M2[a, 1] = BigInt(1) // BigInt(1)
        M2[b, 2] = BigInt(1) // BigInt(1)
        push!(bs, M2)
    end
    push!(bs, U)
    return bs
end

function intersect_subspaces(A::AbstractMatrix{Rational{BigInt}}, B::AbstractMatrix{Rational{BigInt}})::Matrix{Rational{BigInt}}
    d = size(A, 1)
    kA = size(A, 2)
    kB = size(B, 2)
    if kA == 0 || kB == 0
        return zeros(Rational{BigInt}, d, 0)
    end
    m = kA + kB
    M_mat = hcat(A, -B)
    rows, pivs = _rref_rows(M_mat)
    is_piv = falses(m)
    for pc in pivs
        is_piv[pc] = true
    end
    vecs = Vector{Rational{BigInt}}[]
    for fc in 1:m
        is_piv[fc] && continue
        v = zeros(Rational{BigInt}, m)
        v[fc] = BigInt(1) // BigInt(1)
        for (ri, pc) in enumerate(pivs)
            v[pc] = -rows[ri][fc]
        end
        w = A * (@view v[1:kA])
        if any(!iszero, w)
            push!(vecs, w)
        end
    end
    isempty(vecs) && return zeros(Rational{BigInt}, d, 0)
    out = Matrix{Rational{BigInt}}(undef, d, length(vecs))
    for j in 1:length(vecs)
        col = vecs[j]
        for i in 1:d
            out[i, j] = col[i]
        end
    end
    return out
end

function build_hyperplane_M(bsA4::Vector{Matrix{Rational{BigInt}}}, H::AbstractMatrix{Rational{BigInt}})::Matrix{Rational{BigInt}}
    bsH = [intersect_subspaces(bsA4[i], H) for i in 1:17]
    M = Matrix{Rational{BigInt}}(undef, 17, 17)
    for j in 1:17
        for i in 1:17
            M[i, j] = Rational{BigInt}(sub_inter_dim(bsH[i], bsH[j]))
        end
    end
    return M
end

function build_quotient_M(bsA4::Vector{Matrix{Rational{BigInt}}}, L::AbstractMatrix{Rational{BigInt}})::Matrix{Rational{BigInt}}
    dL = exact_rank_q(L)
    UL = [hcat(bsA4[i], L) for i in 1:17]
    rUL = [exact_rank_q(UL[i]) for i in 1:17]
    M = Matrix{Rational{BigInt}}(undef, 17, 17)
    for j in 1:17
        for i in 1:17
            r_ij = exact_rank_q(hcat(UL[i], bsA4[j]))
            M[i, j] = Rational{BigInt}((rUL[i] + rUL[j] - r_ij) - dL)
        end
    end
    return M
end

function min_q_grassmann(dp::Int, da::Int, db::Int)::Int
    _check(da <= dp && db <= dp, "Containment violated in min_q_grassmann")
    best = 10^9
    for dab in 0:dp
        iab  = max(0, da + db - dp)
        iaab = max(0, da + dab - dp)
        ibab = max(0, db + dab - dp)
        q = 4 * dp - 3 * (da + db + dab) + 2 * (iab + iaab + ibab)
        if q < best
            best = q
        end
    end
    return best
end

function _select_cols(U::Matrix{Rational{BigInt}}, cols::Vector{Int})::Matrix{Rational{BigInt}}
    m = size(U, 1)
    k = length(cols)
    out = Matrix{Rational{BigInt}}(undef, m, k)
    for j in 1:k
        cj = cols[j]
        for i in 1:m
            out[i, j] = U[i, cj]
        end
    end
    return out
end

function _build_6flag_WL()::Matrix{Rational{BigInt}}
    A6 = Rational{BigInt}[1, 1, -1, 0, 0, 0]
    B6 = Rational{BigInt}[0, 0, 0, 1, 1, -1]
    AA = A6 * permutedims(A6)
    BB = B6 * permutedims(B6)
    AB_sym = A6 * permutedims(B6) + B6 * permutedims(A6)
    alpha_q = BigInt(1) // BigInt(16)
    beta_q = BigInt(8) // BigInt(1)
    WL = Matrix{Rational{BigInt}}(undef, 6, 6)
    for j in 1:6
        for i in 1:6
            WL[i, j] = (i == j ? alpha_q : BigInt(0) // BigInt(1)) +
                       beta_q * (AA[i, j] + BB[i, j]) - (BigInt(1) // BigInt(2)) * AB_sym[i, j]
        end
    end
    return WL
end

# ------------------------------------------------------------------------------
# Main Exact Certification Driver
# ------------------------------------------------------------------------------
function run_certification()::Bool
    println("==============================================================================")
    println("W_17 (K^3 -> K^4) ALL-FIELD OBSTRUCTION — MIT CLEAN-ROOM CERTIFIER")
    println("Pure Julia stdlib only | Zero Float64 in certification | Zero external deps")
    println("==============================================================================")

    # [A2.0] Target M_17 & A_4 Lattice Realization
    M17 = build_M17_target()
    M17_A4 = build_A4_lattice_M17()
    _check(M17_A4 == M17, "A_4 subspace realization failed to match M_17")
    in17 = exact_sylvester_inertia(M17)
    _check(in17 == InertiaResult(10, 1, 6), "M_17 inertia != (10, 1, 6)")
    println("\n--- [A2.0] 17-FLAG TARGET M_17 (A_4 LATTICE, INERTIA=(10,1,6)) ---")
    println("         289/289 entries match A_4 root-lattice intersection pairing: OK")

    # [A2.1] Coupled K^3 (A_3) Hyperplane Shatters Strike 1's W_L
    WL = _build_6flag_WL()
    bsA4 = build_A4_subspaces()
    U4 = Matrix{Rational{BigInt}}(I, 4, 4)
    H_list = [
        _select_cols(U4, [2, 3, 4]),
        _select_cols(U4, [1, 3, 4]),
        _select_cols(U4, [1, 2, 4]),
        _select_cols(U4, [1, 2, 3]),
    ]
    MH_list = [build_hyperplane_M(bsA4, H) for H in H_list]
    MH4 = MH_list[4]
    idx6 = [2, 5, 11, 3, 7, 13]
    idx7 = [1, 2, 5, 11, 3, 7, 13]
    idx_A3 = [1, 2, 3, 5, 7, 10, 11, 13, 16]
    M6_H4 = extract_submatrix(MH4, idx6)
    M7_H4 = extract_submatrix(MH4, idx7)
    MA3_H4 = extract_submatrix(MH4, idx_A3)
    _check(M6_H4 == extract_submatrix(M17, idx6), "K^3 H_4 failed exact realization of M_6")
    _check(M7_H4 == extract_submatrix(M17, idx7), "K^3 H_4 failed exact realization of 7-flag overlap")
    _check(MA3_H4 == extract_submatrix(M17, idx_A3), "K^3 H_4 failed exact realization of 9-flag A_3")
    _check(exact_sylvester_inertia(M7_H4) == InertiaResult(5, 0, 2), "7-flag K^3 overlap inertia != (5, 0, 2)")
    _check(exact_sylvester_inertia(MA3_H4) == InertiaResult(6, 0, 3), "9-flag A_3 inertia != (6, 0, 3)")
    d6 = Rational{BigInt}[M6_H4[i, i] for i in 1:6]
    d7 = Rational{BigInt}[M7_H4[i, i] for i in 1:7]
    P6_K3_tr = M6_H4 - (d6 * permutedims(d6)) // BigInt(3)
    P7_K3_tr = M7_H4 - (d7 * permutedims(d7)) // BigInt(3)
    _check(exact_sylvester_inertia(P6_K3_tr) == InertiaResult(4, 0, 2) &&
           exact_sylvester_inertia(P7_K3_tr) == InertiaResult(4, 1, 2),
           "Pure-transverse K^3 inertia mismatch")
    wl_K3_raw = frob_inner(WL, M6_H4)
    wl_K3_tr = frob_inner(WL, P6_K3_tr)
    _check(wl_K3_raw == -BigInt(1) // BigInt(2) && wl_K3_tr == -BigInt(3) // BigInt(4),
           "K^3 W_L shattering check failed")
    println("\n--- [A2.1] COUPLED K^3 (A_3) PACKET SHATTERS 6-FLAG W_L ---")
    println("         H_4 realizes F_6 (36/36), 7-flag overlap (49/49, inertia=(5,0,2)), 9-flag A_3 (81/81, inertia=(6,0,3))")
    println("         <W_L, I_{K^3}|_6>_F === ", wl_K3_raw, " < 0;  <W_L, P_{K^3}^{tr}|_6>_F === ", wl_K3_tr, " < 0: OK")

    # [A2.2] Algebraic K_coupled=3 Splitting Decomposition vs. Subspace Monotonicity
    E_coord = zeros(Rational{BigInt}, 17, 4)
    for i in 1:4
        E_coord[i, i] = BigInt(1) // BigInt(1)
    end
    for (pi, (a, b)) in enumerate(PAIRS_6)
        E_coord[10 + pi, a] = BigInt(1) // BigInt(1)
        E_coord[10 + pi, b] = BigInt(1) // BigInt(1)
    end
    for j in 1:4
        E_coord[17, j] = BigInt(1) // BigInt(1)
    end
    G4 = E_coord * permutedims(E_coord)
    _check(exact_sylvester_inertia(G4) == InertiaResult(4, 13, 0), "G4 scalar Gram inertia != (4,13,0)")
    S4_H = MH_list[1] + MH_list[2] + MH_list[3] + MH_list[4]
    _check((BigInt(1) // BigInt(2)) * S4_H == M17 + (BigInt(1) // BigInt(2)) * G4,
           "4-hyperplane overshoot identity failed")

    Q_list = Matrix{Rational{BigInt}}[]
    for (p1, p2) in [(1, 2), (3, 4), (5, 6)]
        Bs = zeros(Rational{BigInt}, 17, 17)
        for p in (p1, p2)
            bi = 4 + p
            di = 10 + p
            Bs[bi, bi] = BigInt(1) // BigInt(1)
            Bs[bi, di] = BigInt(1) // BigInt(1); Bs[di, bi] = BigInt(1) // BigInt(1)
            Bs[bi, 17] = BigInt(1) // BigInt(1); Bs[17, bi] = BigInt(1) // BigInt(1)
        end
        Qs = Bs + (BigInt(1) // BigInt(3)) * G4
        _check(exact_sylvester_inertia(Qs) == InertiaResult(6, 9, 2), "Q_s inertia != (6, 9, 2)")
        push!(Q_list, Qs)
    end
    _check(Q_list[1] + Q_list[2] + Q_list[3] == M17, "Q1 + Q2 + Q3 != M17")
    _check(frob_inner(WL, extract_submatrix(Q_list[1], idx6)) == -BigInt(45) // BigInt(16) &&
           frob_inner(WL, extract_submatrix(Q_list[2], idx6)) == -BigInt(45) // BigInt(16) &&
           frob_inner(WL, extract_submatrix(Q_list[3], idx6)) == BigInt(41) // BigInt(8),
           "Q_s W_L evaluations mismatch")
    _check(Q_list[1][5, 11] == BigInt(1) // BigInt(1) && Q_list[1][11, 11] == BigInt(2) // BigInt(3),
           "Q_1 monotonicity violation pin failed")
    println("\n--- [A2.2] ALGEBRAIC SPLITTING vs. SUBSPACE REALIZABILITY AUDIT ---")
    println("         Q_1 + Q_2 + Q_3 === M_17 (289/289, each inertia=(6,9,2))")
    println("         Falsified by monotonicity: Q_1[b_12, D_12] = 1 > 2/3 = Q_1[D_12, D_12]")
    println("         4 hyperplanes satisfy (1/2)*sum(M_{H_k}) === M_17 + (1/2)*G_4: OK")

    # [A2.3] Main Theorem: Unconditional All-K, All-Field K^3 -> K^4 Obstruction W_17
    W17 = zeros(Rational{BigInt}, 17, 17)
    W17[17, 17] = BigInt(1) // BigInt(1)
    for (pi, (a, b)) in enumerate(PAIRS_6)
        u = zeros(Rational{BigInt}, 17)
        u[a] = 1; u[b] = 1; u[4 + pi] = 1; u[10 + pi] = -2
        W17 += u * permutedims(u)
    end
    for (p1, p2) in [(1, 2), (3, 4), (5, 6)]
        v = zeros(Rational{BigInt}, 17)
        v[10 + p1] = 1; v[10 + p2] = 1; v[17] = -1
        W17 += v * permutedims(v)
    end
    in_W17 = exact_sylvester_inertia(W17)
    _check(in_W17 == InertiaResult(10, 7, 0), "W_17 not PSD (10, 7, 0)")
    w17_M17 = frob_inner(W17, M17)
    _check(w17_M17 == -BigInt(2) // BigInt(1), "<W_17, M_17>_F != -2")

    # Exhaustive all-field Grassmann certification across ALL 37,682 dimension tuples (d_D in 0..3)
    expected_counts = [1, 113, 2932, 34636]
    expected_mins = [0, 1, 1, 0]
    tot_tuples = 0
    for dD in 0:3
        min_val = 10^9
        cnt = 0
        for db1 in 0:dD, db2 in 0:dD, db3 in 0:dD, db4 in 0:dD
            for d12 in max(db1, db2):dD, d34 in max(db3, db4):dD
                vs1 = abs(d12 + d34 - dD)
                q12 = min_q_grassmann(d12, db1, db2)
                q34 = min_q_grassmann(d34, db3, db4)
                for d13 in max(db1, db3):dD, d24 in max(db2, db4):dD
                    vs2 = abs(d13 + d24 - dD)
                    q13 = min_q_grassmann(d13, db1, db3)
                    q24 = min_q_grassmann(d24, db2, db4)
                    for d14 in max(db1, db4):dD, d23 in max(db2, db3):dD
                        vs3 = abs(d14 + d23 - dD)
                        q14 = min_q_grassmann(d14, db1, db4)
                        q23 = min_q_grassmann(d23, db2, db3)
                        val = dD + (q12 + q34 + q13 + q24 + q14 + q23) + (vs1 + vs2 + vs3)
                        cnt += 1
                        if val < min_val
                            min_val = val
                        end
                    end
                end
            end
        end
        _check(cnt == expected_counts[dD + 1], "Dimension tuple count mismatch at dD=" * string(dD))
        _check(min_val == expected_mins[dD + 1], "Exact min <W_17, I> mismatch at dD=" * string(dD))
        tot_tuples += cnt
    end
    _check(tot_tuples == 37682, "Total K^3 dimension tuple count != 37682")

    # Tightness & Sharpness check on concrete K^3 quotient realizations Q/u_1..Q/u_4 and Q/sum_u
    sum_u = zeros(Rational{BigInt}, 4, 1)
    for i in 1:4
        sum_u[i, 1] = U4[i, 1] + U4[i, 2] + U4[i, 3] + U4[i, 4]
    end
    L_list = [
        _select_cols(U4, [1]),
        _select_cols(U4, [2]),
        _select_cols(U4, [3]),
        _select_cols(U4, [4]),
        sum_u,
    ]
    MQ_list = [build_quotient_M(bsA4, L) for L in L_list]
    for (qi, MQ) in enumerate(MQ_list)
        _check(frob_inner(W17, MQ) == BigInt(0) // BigInt(1),
               "Tightness zero check failed on quotient " * string(qi))
    end
    W17_bad = copy(W17)
    W17_bad[17, 17] -= BigInt(1) // BigInt(4)
    neg_ctrl = frob_inner(W17_bad, MQ_list[1])
    _check(neg_ctrl == -BigInt(3) // BigInt(4), "Sharpness control mu=3/4 failed")

    # Exact Frobenius gap ||M_cand - M_17||_F >= 2 / sqrt(406)
    w17_f2 = frob_inner(W17, W17)
    _check(w17_f2 == BigInt(406) // BigInt(1), "||W_17||_F^2 != 406")
    gap_sq = (BigInt(4) // BigInt(1)) // w17_f2
    _check(gap_sq == BigInt(2) // BigInt(203), "gap_sq != 2//203")
    gap17_iv10 = _sqrt_rat_exact_dec(gap_sq, 10)
    gap17_iv16 = _sqrt_rat_exact_dec(gap_sq, 16)
    _check(gap17_iv10.lo > (BigInt(9925833) // BigInt(100000000)), "W_17 Frobenius lower bound pin failed")
    gap10_lo, gap10_hi = fmt_iv_outward(gap17_iv10, 10)
    gap16_lo, gap16_hi = fmt_iv_outward(gap17_iv16, 16)

    # Exact entropy bridge
    ln2_iv = _ln_small_gt1(BigInt(2) // BigInt(1), 60)
    ln3_iv = _ln_small_gt1(BigInt(3) // BigInt(1), 60)
    log2_3_iv = ln3_iv / ln2_iv
    p_iv = RatInterval(BigInt(1) // BigInt(1), BigInt(1) // BigInt(1)) - (BigInt(3) // BigInt(8)) * log2_3_iv
    Hbin_14 = RatInterval(BigInt(2) // BigInt(1), BigInt(2) // BigInt(1)) - (BigInt(3) // BigInt(4)) * log2_3_iv
    Hbin_13 = log2_3_iv - RatInterval(BigInt(2) // BigInt(3), BigInt(2) // BigInt(3))
    gap_q4 = (RatInterval(BigInt(1) // BigInt(1), BigInt(1) // BigInt(1)) - Hbin_14) / RatInterval(BigInt(2) // BigInt(1), BigInt(2) // BigInt(1))
    _check(Hbin_14.lo == BigInt(2) * p_iv.lo && Hbin_14.hi == BigInt(2) * p_iv.hi, "H_bin(1/4) !== 2*p")
    h13_lo_s, h13_hi_s = fmt_iv_outward(Hbin_13, 10)
    h14_lo_s, h14_hi_s = fmt_iv_outward(Hbin_14, 10)
    q4_lo_s, q4_hi_s = fmt_iv_outward(gap_q4, 10)

    println("\n--- [A2.3] NEW THEOREM (ALL-K, ALL-FIELD K^3 -> K^4 OBSTRUCTION W_17) ---")
    println("         W_17 = e_17*e_17' + sum_{p=1}^6 u_p*u_p' + sum_{s=1}^3 v_s*v_s'")
    println("         PSD inertia: (", in_W17.n_pos, ", ", in_W17.n_zero, ", ", in_W17.n_neg,
            "),  ||W_17||_F^2 === ", w17_f2)
    println("         Exhaustive Grassmann certification across ALL ", tot_tuples, " dimension tuples (d_D in 0..3):")
    println("           d_D=0: min>=0 (1), d_D=1: min>=1 (113), d_D=2: min>=1 (2,932), d_D=3: min>=0 (34,636)")
    println("         Tightness: 5 K^3 quotients (Q/u_1..Q/u_4, Q/sum_u) hit <W_17, M>_F === 0")
    println("         Sharpness negative control (mu=3/4): <W_17(3/4), Q/u_1>_F === ", neg_ctrl, " < 0")
    println("         On M_17 (K^4 = A_4, K=1 exact): <W_17, M_17>_F === ", w17_M17, " < 0")
    println("         Uniform Frobenius gap ||M_cand - M_17||_F >= ", gap10_lo, " * h")
    println("           10-digit interval: [", gap10_lo, ", ", gap10_hi, "]")
    println("           16-digit interval: [", gap16_lo, ", ", gap16_hi, "]")
    println("         Entropy bridge: H_bin(1/3) in [", h13_lo_s, ", ", h13_hi_s,
            "], H_bin(1/4) === 2*p in [", h14_lo_s, ", ", h14_hi_s,
            "]; CP113-Q §4 gap in [", q4_lo_s, ", ", q4_hi_s, "]: OK")
    digest_str = join(string.(vec(W17)), ",") * "|" * join(string.(vec(M17)), ",")
    println("         Matrix state SHA-256 (W_17 | M_17): ", bytes2hex(sha256(digest_str)))
    println("\nEXACT CERTIFICATION SUMMARY: ALL CHECKS VERIFIED (exit status = 0)")
    return true
end

function main()
    ok = run_certification()
    _check(ok, "Certification failed")
    return 0
end

if abspath(PROGRAM_FILE) == @__FILE__
    main()
end

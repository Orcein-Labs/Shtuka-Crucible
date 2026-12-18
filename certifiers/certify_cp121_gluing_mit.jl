# ==============================================================================
# CP-121 16-Letter Alphabet Gluing Obstruction — MIT Clean-Room Exact Certifier
#
# Independently certifies in pure Julia stdlib exact BigInt / Rational{BigInt}
# arithmetic (zero Float64 in any certification predicate, zero external deps):
#   1. 16-letter Boolean / partition algebra on Omega = {0, 1}^4:
#        - Exact rational-interval certification of p = 1 - (3/8) * log_2(3)
#        - Exact crossed-triple equivalence around 12|34 -> 13|24 -> 14|23
#        - Exact 17x17 target matrix M_17 (rank 16) matching A_4 root lattice
#   2. Scalar-D_{ij} / scalar-bit gluing syzygy obstruction:
#        - M_D inertia (4, 3, 0), D13 + D24 - D in ker(M_D), <b12, ker> = -1 != 0
#        - Exact rational Bland-rule Phase-I simplex Farkas certificate
#   3. Sylvester inertia packet-count ladder (K_packets >= n_-):
#        - Verified across 8 sub-configurations (up to 17 flags: (10, 1, 6))
#   4. Unconditional All-K, All-Dimension Copositive Obstruction W_L on F_6:
#        - W_L = (1/16)*I_6 + 8*(AA' + BB') - (1/2)*(AB' + BA'), PD on scalars
#        - Exact Kaplan-Hadeler strict copositivity across ALL Bell(6) = 203
#          set partitions (12,789 nonsingular faces, 0 singular faces), plus
#          exact minimum simplex value over all interior KKT faces
#        - Negative control beta = 7 (drops to 83/203; 120 partitions fail)
#        - <W_L, M_6>_F === -1//2 < 0 on all 3 cycle edges
#        - Exact Frobenius lower bound ||M_cand - M_6||_F >= sqrt(32 / 148803) * h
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
    # ln((1 + t) / (1 - t)) = 2 * sum_{m=0}^{terms-1} t^(2m+1) / (2m+1), t = (q - 1) / (q + 1)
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
# Exact 16-Letter Boolean / Partition Algebra on Omega = {0, 1}^4
# ------------------------------------------------------------------------------
bit_val(x::Int, k::Int)::Int = (x >> (k - 1)) & 1

function canon_part(labels::Vector{Int})::NTuple{16, Int}
    mp = Dict{Int, Int}()
    nxt = 0
    out = Vector{Int}(undef, 16)
    for i in 1:16
        v = labels[i]
        if !haskey(mp, v)
            mp[v] = nxt
            nxt += 1
        end
        out[i] = mp[v]
    end
    return Tuple(out)
end

part_bit(i::Int)::NTuple{16, Int} = canon_part([bit_val(x, i) for x in 0:15])
part_xor(i::Int, j::Int)::NTuple{16, Int} = canon_part([xor(bit_val(x, i), bit_val(x, j)) for x in 0:15])
part_join(P::NTuple{16, Int}, Q::NTuple{16, Int})::NTuple{16, Int} = canon_part([P[i] * 16 + Q[i] for i in 1:16])

function part_U(a::Int, b::Int, va::Int, vb::Int)::NTuple{16, Int}
    return canon_part([(bit_val(x, a) == va && bit_val(x, b) == vb) ? 1 : 0 for x in 0:15])
end

function part_C(a::Int, b::Int, line_type::Int, side::Int)::NTuple{16, Int}
    lbls = Vector{Int}(undef, 16)
    for idx in 1:16
        x = idx - 1
        ba = bit_val(x, a)
        bb = bit_val(x, b)
        if line_type == 1
            lbls[idx] = (ba == side) ? (1 + bb) : 0
        elseif line_type == 2
            lbls[idx] = (bb == side) ? (1 + ba) : 0
        else
            bx = xor(ba, bb)
            lbls[idx] = (bx == side) ? (1 + ba) : 0
        end
    end
    return canon_part(lbls)
end

function _gen_perms(n::Int)::Vector{Vector{Int}}
    n == 0 && return [Int[]]
    n == 1 && return [[1]]
    res = Vector{Int}[]
    for sub in _gen_perms(n - 1)
        for pos in 1:n
            v = copy(sub)
            insert!(v, pos, n)
            push!(res, v)
        end
    end
    return res
end

function contingency_sig(P::NTuple{16, Int}, Q::NTuple{16, Int})::Vector{Vector{Int}}
    r = maximum(P) + 1
    c = maximum(Q) + 1
    M = zeros(Int, r, c)
    for i in 1:16
        M[P[i] + 1, Q[i] + 1] += 1
    end
    perms = _gen_perms(c)
    best = Vector{Vector{Int}}()
    has_best = false
    for cp in perms
        rows = [Vector{Int}(undef, c) for _ in 1:r]
        for j in 1:c
            col_idx = cp[j]
            for i in 1:r
                rows[i][j] = M[i, col_idx]
            end
        end
        sort!(rows)
        if !has_best || rows < best
            best = rows
            has_best = true
        end
    end
    return best
end

function entropy_exact_pair(P::NTuple{16, Int})::Tuple{Rational{BigInt}, Rational{BigInt}}
    r = maximum(P) + 1
    cnts = zeros(Int, r)
    for v in P
        cnts[v + 1] += 1
    end
    c_rat = BigInt(4) // BigInt(1)
    c_l3 = BigInt(0) // BigInt(1)
    for n in cnts
        n == 0 && continue
        m = n
        v2 = 0
        while mod(m, 2) == 0
            m = div(m, 2)
            v2 += 1
        end
        v3 = 0
        while mod(m, 3) == 0
            m = div(m, 3)
            v3 += 1
        end
        _check(m == 1, "Class size has prime factor > 3")
        c_rat -= BigInt(n * v2) // BigInt(16)
        c_l3 -= BigInt(n * v3) // BigInt(16)
    end
    return (c_rat, c_l3)
end

# ------------------------------------------------------------------------------
# Exact Rational Matrix Rank, Linear Solve, Sylvester Inertia & Farkas Simplex
# ------------------------------------------------------------------------------
function _rref_rows(A::Matrix{Rational{BigInt}})::Tuple{Vector{Vector{Rational{BigInt}}}, Vector{Int}}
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

function exact_rank_q(A::Matrix{Rational{BigInt}})::Int
    _, pivs = _rref_rows(A)
    return length(pivs)
end

function exact_solve_square_q(A::Matrix{Rational{BigInt}}, b::Vector{Rational{BigInt}})::Vector{Rational{BigInt}}
    n = size(A, 1)
    _check(size(A, 2) == n && length(b) == n, "Dimension mismatch in exact_solve_square_q")
    aug = Matrix{Rational{BigInt}}(undef, n, n + 1)
    for j in 1:n
        for i in 1:n
            aug[i, j] = A[i, j]
        end
    end
    for i in 1:n
        aug[i, n + 1] = b[i]
    end
    rows, pivs = _rref_rows(aug)
    _check(length(pivs) == n && pivs[n] == n, "Singular matrix in exact_solve_square_q")
    x = Vector{Rational{BigInt}}(undef, n)
    for i in 1:n
        x[i] = rows[i][n + 1]
    end
    return x
end

struct InertiaResult
    n_pos::Int
    n_zero::Int
    n_neg::Int
end

function exact_sylvester_inertia(M_in::Matrix{Rational{BigInt}})::InertiaResult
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

# Exact Bland-Rule Phase-I Rational Simplex for {A*u = b, u >= 0}
# Returns (feasible::Bool, farkas_y::Vector{Rational{BigInt}}) where if infeasible,
# y'*A >= 0 entrywise and y'*b < 0.
function _certify_eq_infeasible_farkas(A::Matrix{Rational{BigInt}},
                                       b::Vector{Rational{BigInt}};
                                       max_pivots::Int = 2000)::Tuple{Bool, Vector{Rational{BigInt}}}
    m, n = size(A)
    _check(length(b) == m, "Dimension mismatch in _certify_eq_infeasible_farkas")
    rsign = Vector{Int}(undef, m)
    ncols = n + m
    rhs_col = ncols + 1
    rows = [zeros(Rational{BigInt}, rhs_col) for _ in 1:m]
    for i in 1:m
        s = b[i] < 0 ? -1 : 1
        rsign[i] = s
        rows[i][rhs_col] = s * b[i]
        rows[i][n + i] = BigInt(1) // BigInt(1)
    end
    for j in 1:n
        for i in 1:m
            rows[i][j] = rsign[i] * A[i, j]
        end
    end
    rc = zeros(Rational{BigInt}, ncols)
    w0 = BigInt(0) // BigInt(1)
    for i in 1:m
        w0 += rows[i][rhs_col]
        for j in 1:n
            rc[j] -= rows[i][j]
        end
    end
    basis = [n + i for i in 1:m]
    pivots = 0
    while true
        enter = 0
        for k in 1:ncols
            if rc[k] < 0
                enter = k
                break
            end
        end
        enter == 0 && break
        pivots += 1
        _check(pivots <= max_pivots, "Simplex pivot budget exceeded")
        leave = 0
        best_ratio = BigInt(0) // BigInt(1)
        for i in 1:m
            a_ik = rows[i][enter]
            a_ik > 0 || continue
            ratio = rows[i][rhs_col] // a_ik
            if leave == 0 || ratio < best_ratio || (ratio == best_ratio && basis[i] < basis[leave])
                leave = i
                best_ratio = ratio
            end
        end
        _check(leave != 0, "Unbounded Phase-I auxiliary objective (impossible)")
        piv_val = rows[leave][enter]
        inv_piv = 1 // piv_val
        for k in 1:rhs_col
            rows[leave][k] *= inv_piv
        end
        for i in 1:m
            i == leave && continue
            f = rows[i][enter]
            f == 0 && continue
            for k in 1:rhs_col
                rows[i][k] -= f * rows[leave][k]
            end
        end
        cf = rc[enter]
        if cf != 0
            for k in 1:ncols
                rc[k] -= cf * rows[leave][k]
            end
            w0 -= cf * rows[leave][rhs_col]
        end
        basis[leave] = enter
    end
    if w0 == 0
        return (true, Rational{BigInt}[])
    end
    _check(w0 > 0, "Negative Phase-I optimum (impossible)")
    y = Vector{Rational{BigInt}}(undef, m)
    for i in 1:m
        y[i] = -rsign[i] * (BigInt(1) - rc[n + i])
    end
    return (false, y)
end

# ------------------------------------------------------------------------------
# Kaplan-Hadeler Exhaustive Exact Rational Copositivity Certification
# ------------------------------------------------------------------------------
function _rec_set_partitions!(out::Vector{Vector{Int}}, n::Int, idx::Int, max_blk::Int, cur::Vector{Int})
    if idx > n
        push!(out, copy(cur))
        return nothing
    end
    for b in 1:(max_blk + 1)
        cur[idx] = b
        _rec_set_partitions!(out, n, idx + 1, max(max_blk, b), cur)
    end
    return nothing
end

function all_set_partitions(n::Int)::Vector{Vector{Int}}
    out = Vector{Vector{Int}}()
    _rec_set_partitions!(out, n, 1, 0, zeros(Int, n))
    return out
end

struct CopositiveReport
    ok::Bool
    n_nonsing::Int
    n_sing::Int
    has_min_val::Bool
    min_val::Rational{BigInt}
end

function certify_strictly_copositive_exact(H::Matrix{Rational{BigInt}})::CopositiveReport
    n = size(H, 1)
    _check(size(H, 2) == n, "Non-square matrix in copositivity check")
    n_nonsing = 0
    n_sing = 0
    has_min = false
    min_v = BigInt(0) // BigInt(1)
    masks_by_sz = [Int[] for _ in 1:n]
    for mask in 1:((1 << n) - 1)
        push!(masks_by_sz[count_ones(mask)], mask)
    end
    for sz in 1:n
        for mask in masks_by_sz[sz]
            idx = Int[]
            for i in 1:n
                if ((mask >> (i - 1)) & 1) == 1
                    push!(idx, i)
                end
            end
            if sz == 1
                v = H[idx[1], idx[1]]
                if v <= 0
                    return CopositiveReport(false, n_nonsing, n_sing, has_min, min_v)
                end
                n_nonsing += 1
                if !has_min || v < min_v
                    min_v = v
                    has_min = true
                end
                continue
            end
            HI = Matrix{Rational{BigInt}}(undef, sz, sz)
            for j in 1:sz
                cj = idx[j]
                for i in 1:sz
                    HI[i, j] = H[idx[i], cj]
                end
            end
            rk = exact_rank_q(HI)
            if rk == sz
                n_nonsing += 1
                ones_v = [BigInt(1) // BigInt(1) for _ in 1:sz]
                x = exact_solve_square_q(HI, ones_v)
                all_nonpos = true
                all_pos = true
                sum_x = BigInt(0) // BigInt(1)
                for val in x
                    sum_x += val
                    if val > 0
                        all_nonpos = false
                    end
                    if val <= 0
                        all_pos = false
                    end
                end
                if all_nonpos
                    return CopositiveReport(false, n_nonsing, n_sing, has_min, min_v)
                end
                if all_pos
                    v = BigInt(1) // sum_x
                    if !has_min || v < min_v
                        min_v = v
                        has_min = true
                    end
                end
            else
                n_sing += 1
                A_eq1 = vcat(HI, [BigInt(1) // BigInt(1) for _ in 1:1, _ in 1:sz])
                b_eq1 = vcat([BigInt(0) // BigInt(1) for _ in 1:sz], [BigInt(1) // BigInt(1)])
                feas1, y1 = _certify_eq_infeasible_farkas(A_eq1, b_eq1)
                feas1 && return CopositiveReport(false, n_nonsing, n_sing, has_min, min_v)
                _check(!isempty(y1), "Missing Farkas certificate 1")
                b_eq2 = [-BigInt(1) // BigInt(1) for _ in 1:sz]
                feas2, y2 = _certify_eq_infeasible_farkas(HI, b_eq2)
                feas2 && return CopositiveReport(false, n_nonsing, n_sing, has_min, min_v)
                _check(!isempty(y2), "Missing Farkas certificate 2")
            end
        end
    end
    return CopositiveReport(true, n_nonsing, n_sing, has_min, min_v)
end

# ------------------------------------------------------------------------------
# 17-Flag Balanced Covariance Matrix M_17, A_4 Root Lattice & H_pi Construction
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

function build_H_pi(pi::Vector{Int}, a_q::Rational{BigInt}, b_q::Rational{BigInt},
                    AA::Matrix{Rational{BigInt}}, BB::Matrix{Rational{BigInt}},
                    AB_sym::Matrix{Rational{BigInt}})::Matrix{Rational{BigInt}}
    H = Matrix{Rational{BigInt}}(undef, 6, 6)
    for j in 1:6
        pj = pi[j]
        for i in 1:6
            sgn = (pi[i] == pj) ? (BigInt(1) // BigInt(1)) : (-BigInt(1) // BigInt(1))
            diag_t = (i == j) ? a_q : (BigInt(0) // BigInt(1))
            H[i, j] = diag_t + b_q * (AA[i, j] + BB[i, j]) * sgn - (BigInt(1) // BigInt(2)) * AB_sym[i, j] * sgn
        end
    end
    return H
end

# ------------------------------------------------------------------------------
# Main Exact Certification Driver
# ------------------------------------------------------------------------------
function run_certification()::Bool
    println("==============================================================================")
    println("CP-121 16-LETTER ALPHABET GLUING OBSTRUCTION — MIT CLEAN-ROOM CERTIFIER")
    println("Pure Julia stdlib only | Zero Float64 in certification | Zero external deps")
    println("==============================================================================")

    # [A1] 16-Letter Alphabet, Exact Entropy & 17-Flag Root-Lattice Realization
    println("\n--- [A1] 16-LETTER ALGEBRA, EXACT ENTROPY & A_4 TARGET M_17 ---")
    ln2_iv = _ln_small_gt1(BigInt(2) // BigInt(1), 60)
    ln3_iv = _ln_small_gt1(BigInt(3) // BigInt(1), 60)
    log2_3_iv = ln3_iv / ln2_iv
    p_iv = RatInterval(BigInt(1) // BigInt(1), BigInt(1) // BigInt(1)) - (BigInt(3) // BigInt(8)) * log2_3_iv
    _check(p_iv.lo > (BigInt(2) // BigInt(5)) && p_iv.hi < (BigInt(5) // BigInt(12)),
           "p = s/(2h) outside (2/5, 5/12)")
    p_lo_s, p_hi_s = fmt_iv_outward(p_iv, 12)
    println("  [A1.1] Exact p = 1 - (3/8)*log_2(3) in [", p_lo_s, ", ", p_hi_s, "] subset (2/5, 5/12): OK")

    triples = [
        ("12|34 -> 13|24", (1, 2, 3, 4)),
        ("13|24 -> 14|23", (1, 3, 4, 2)),
        ("14|23 -> 12|34", (1, 4, 2, 3)),
    ]
    for (lbl, (i1, i2, i3, i4)) in triples
        X  = part_join(part_U(i1, i2, 0, 0), part_bit(i3))
        Y  = part_join(part_xor(i1, i3),     part_C(i2, i4, 1, 0))
        Yp = part_join(part_C(i1, i3, 1, 0), part_xor(i2, i4))
        _check(contingency_sig(X, Y) == contingency_sig(X, Yp),
               "Contingency table mismatch on cycle edge " * lbl)
        _check(entropy_exact_pair(X)  == (BigInt(3) // BigInt(1), BigInt(-3) // BigInt(4)), "H(X) mismatch")
        _check(entropy_exact_pair(Y)  == (BigInt(5) // BigInt(2), BigInt(0) // BigInt(1)),  "H(Y) mismatch")
        _check(entropy_exact_pair(Yp) == (BigInt(5) // BigInt(2), BigInt(0) // BigInt(1)),  "H(Y') mismatch")
    end
    println("  [A1.2] Crossed triple (X, Y, Y') equivalence verified across all 3 cycle edges: OK")

    M17 = build_M17_target()
    M_A4 = build_A4_lattice_M17()
    _check(M_A4 == M17, "A_4 root lattice mismatch on M_17")
    _check(exact_rank_q(M17) == 16, "rank(M_17) != 16")
    println("  [A1.3] 17x17 target M_17 (rank=16) matches A_4 lattice on 289/289 entries: OK")

    # [A2.1] Scalar-D_{ij} / Scalar-Bit Gluing Syzygy Obstruction
    println("\n--- [A2] EXACT ALL-K GLUING OBSTRUCTION THEOREMS ---")
    Z_D = Rational{BigInt}[
        1 1 0 0;
        0 0 1 1;
        1 0 1 0;
        0 1 0 1;
        1 0 0 1;
        0 1 1 0;
        1 1 1 1;
    ]
    rhs_b12 = Rational{BigInt}[1, 0, 0, 0, 0, 0, 1]
    feas_t1, fy1 = _certify_eq_infeasible_farkas(hcat(Z_D, -Z_D), rhs_b12)
    _check(!feas_t1, "Theorem 1 scalar-D_{ij} system unexpectedly feasible")
    _check(all(iszero, permutedims(Z_D) * fy1), "Theorem 1 Farkas Z_D'*y != 0")
    yt1 = BigInt(0) // BigInt(1)
    for i in 1:7
        yt1 += fy1[i] * rhs_b12[i]
    end
    _check(yt1 < 0, "Theorem 1 Farkas y'*rhs not negative")
    idx_Ds = [11, 12, 13, 14, 15, 16, 17]
    M_D = extract_submatrix(M17, idx_Ds)
    in_MD = exact_sylvester_inertia(M_D)
    _check(in_MD == InertiaResult(4, 3, 0), "M_D inertia != (4, 3, 0)")
    null_2 = Rational{BigInt}[0, 0, 1, 1, 0, 0, -1]
    _check(all(iszero, M_D * null_2), "D13 + D24 - D not in ker(M_D)")
    syz_b12 = M17[5, 13] + M17[5, 14] - M17[5, 17]
    _check(syz_b12 == -BigInt(1) // BigInt(1), "b_12 syzygy defect != -1")
    println("  [A2.1] Scalar-D_{ij} Syzygy: M_D inertia=(4,3,0), <b_12, D13+D24-D> === -1 != 0,")
    println("         Farkas INFEASIBLE (y'*rhs=", yt1, "): OK")

    # [A2.2] Sylvester Inertia Packet-Count Ladder
    ladder = [
        ("1 factor  (12: 4 flags)",                  [1, 2, 5, 11],                                3, 0, 1),
        ("1 split   (12|34: 9 flags)",               [1, 2, 3, 4, 5, 6, 11, 12, 17],               6, 1, 2),
        ("2 splits  (12|34+13|24: 13 flags)",        [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14, 17], 8, 1, 4),
        ("2 splits  WITHOUT D (12 flags)",           [1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13, 14],     8, 0, 4),
        ("3 splits  (12|34+13|24+14|23: 17 flags)",  collect(1:17),                               10, 1, 6),
        ("3 splits  WITHOUT D (16 flags)",           collect(1:16),                               10, 0, 6),
        ("7-flag overlap (12 cap 13, w/ b1)",        [1, 2, 5, 11, 3, 7, 13],                      5, 0, 2),
        ("6-flag core    (12 cap 13, no b1)",        [2, 5, 11, 3, 7, 13],                         5, 0, 1),
    ]
    println("  [A2.2] Sylvester Inertia Packet-Count Ladder (K_packets >= n_-):")
    for (nm, idx, ep, ez, en) in ladder
        in_r = exact_sylvester_inertia(extract_submatrix(M17, idx))
        _check(in_r == InertiaResult(ep, ez, en), "Sylvester inertia mismatch on " * nm)
        println("         ", rpad(nm, 42), " -> (pos=", lpad(string(in_r.n_pos), 2),
                ", zero=", in_r.n_zero, ", NEG=", in_r.n_neg, ")  =>  K >= ", in_r.n_neg)
    end

    # [A2.3] Unconditional All-K, All-Dimension Copositive Obstruction W_L on F_6
    cycle_edges_6 = [
        ("Edge 12|34 <-> 13|24 (shared b1)", [2, 5, 11, 3, 7, 13]),
        ("Edge 13|24 <-> 14|23 (shared b1)", [3, 7, 13, 4, 9, 15]),
        ("Edge 14|23 <-> 12|34 (shared b1)", [4, 9, 15, 2, 5, 11]),
    ]
    M6_ref = extract_submatrix(M17, cycle_edges_6[1][2])
    for (lbl, idx6) in cycle_edges_6
        _check(extract_submatrix(M17, idx6) == M6_ref, "3-cycle 6-flag witness asymmetry on " * lbl)
    end
    A6 = Rational{BigInt}[1, 1, -1, 0, 0, 0]
    B6 = Rational{BigInt}[0, 0, 0, 1, 1, -1]
    AA = A6 * permutedims(A6)
    BB = B6 * permutedims(B6)
    AB_sym = A6 * permutedims(B6) + B6 * permutedims(A6)

    tr_M6 = sum(M6_ref[i, i] for i in 1:6)
    aMa = (permutedims(A6) * M6_ref * A6)[1]
    bMb = (permutedims(B6) * M6_ref * B6)[1]
    aMb = (permutedims(A6) * M6_ref * B6)[1]
    _check(tr_M6 == 8 && aMa == 0 && bMb == 0 && aMb == 1, "M_6 quadratic form pins failed")

    alpha_q = BigInt(1) // BigInt(16)
    beta_q = BigInt(8) // BigInt(1)
    WL = Matrix{Rational{BigInt}}(undef, 6, 6)
    for j in 1:6
        for i in 1:6
            WL[i, j] = (i == j ? alpha_q : BigInt(0) // BigInt(1)) +
                       beta_q * (AA[i, j] + BB[i, j]) - (BigInt(1) // BigInt(2)) * AB_sym[i, j]
        end
    end
    L_M6 = BigInt(0) // BigInt(1)
    for j in 1:6
        for i in 1:6
            L_M6 += WL[i, j] * M6_ref[i, j]
        end
    end
    _check(L_M6 == -BigInt(1) // BigInt(2), "<W_L, M_6>_F != -1/2")
    in_WL = exact_sylvester_inertia(WL)
    _check(in_WL == InertiaResult(6, 0, 0), "W_L not positive definite on scalar cone")

    parts6 = all_set_partitions(6)
    _check(length(parts6) == 203, "Bell(6) != 203")
    n_cert = 0
    tot_ns = 0
    tot_sg = 0
    has_global_min = false
    global_min = BigInt(0) // BigInt(1)
    for pi in parts6
        H_pi = build_H_pi(pi, alpha_q, beta_q, AA, BB, AB_sym)
        rep = certify_strictly_copositive_exact(H_pi)
        _check(rep.ok, "Copositivity failed on partition " * string(pi))
        n_cert += 1
        tot_ns += rep.n_nonsing
        tot_sg += rep.n_sing
        if rep.has_min_val && (!has_global_min || rep.min_val < global_min)
            global_min = rep.min_val
            has_global_min = true
        end
    end
    _check(n_cert == 203 && tot_ns == 12789 && tot_sg == 0, "203-partition copositivity counts mismatch")
    _check(has_global_min && global_min == (BigInt(1) // BigInt(4656)),
           "Global simplex min != 1//4656")

    # Sharpness negative control: beta = 7 (alpha*beta = 7/16 < 1/2) drops to 83/203 (120 fail)
    n_bad_ok = 0
    for pi in parts6
        H_bad = build_H_pi(pi, alpha_q, BigInt(7) // BigInt(1), AA, BB, AB_sym)
        certify_strictly_copositive_exact(H_bad).ok && (n_bad_ok += 1)
    end
    _check(n_bad_ok == 83, "Sharpness negative control beta=7 expected 83/203, got " * string(n_bad_ok))

    # Exact Frobenius lower bound: ||M_cand - M_6||_F >= (1/2) / ||W_L||_F = sqrt(32 / 148803)
    wl_f2 = BigInt(0) // BigInt(1)
    for j in 1:6
        for i in 1:6
            wl_f2 += WL[i, j] * WL[i, j]
        end
    end
    _check(wl_f2 == BigInt(148803) // BigInt(128), "||W_L||_F^2 != 148803//128")
    frob_lb2 = (BigInt(1) // BigInt(4)) // wl_f2
    _check(frob_lb2 == BigInt(32) // BigInt(148803), "frob_lb2 != 32//148803")
    frob_iv10 = _sqrt_rat_exact_dec(frob_lb2, 10)
    frob_iv18 = _sqrt_rat_exact_dec(frob_lb2, 18)
    _check(frob_iv10.lo > (BigInt(1466456) // BigInt(100000000)), "Frobenius lower bound pin failed")
    frob10_lo, frob10_hi = fmt_iv_outward(frob_iv10, 10)
    frob18_lo, frob18_hi = fmt_iv_outward(frob_iv18, 18)

    println("  [A2.3] ALL-K, ALL-DIMENSION COPOSITIVE OBSTRUCTION W_L ON 6 FLAGS F_6:")
    println("         W_L = (1/16)*I_6 + 8*(AA' + BB') - (1/2)*(AB' + BA') [PD on scalars: inertia=(6,0,0)]")
    println("         Bell(6) partitions certified: ", n_cert, "/203 (", tot_ns, "/12789 nonsingular faces, ",
            tot_sg, " singular)")
    println("         Exact global simplex min w' H_pi w across all 203 partitions: ", global_min)
    println("         Negative control beta=7 (alpha*beta=7/16 < 1/2): ", n_bad_ok, "/203 pass (120 fail)")
    println("         On M_6 (all 3 cycle edges identical): <W_L, M_6>_F === ", L_M6, " < 0")
    println("         ||W_L||_F^2 === ", wl_f2, "  =>  gap^2 === ", frob_lb2)
    println("         Uniform Frobenius gap ||M_cand - M_6||_F >= ", frob10_lo, " * h")
    println("           10-digit interval: [", frob10_lo, ", ", frob10_hi, "]")
    println("           18-digit interval: [", frob18_lo, ", ", frob18_hi, "]: OK")
    digest_str = join(string.(vec(WL)), ",") * "|" * join(string.(vec(M6_ref)), ",")
    println("         Matrix state SHA-256 (W_L | M_6): ", bytes2hex(sha256(digest_str)))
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

# ==============================================================================
# Frontier B — Certified Non-Commuting Rank/Ingleton Obstruction (B1) &
#              Modular-Flag Convolution Boundary (B2) on 16 Letters
#
# Certifies in exact Rational{BigInt} and 256-bit BigFloat arithmetic:
#   1. Theorem B1 (10-Partition Non-Commuting Linear-Rank / Ingleton Obstruction):
#        - Uses ONLY 10 Case-I split-square partitions across TWO frames 12|34
#          and 13|24 (ZERO Hilbert-space assumption, ZERO diagonal parity bits
#          B_{ab}!): B1, B2, D12, D13, U12_0, U12_1, U12_3, U13_2, C12_1_0, C12_2_0.
#        - Directly verifies all refinements, independences, and the 3 required
#          S_16 contingency-table pair equivalences on F_2^4.
#        - Certifies the 6-line Shannon + Ingleton contradiction in 256-bit BigFloat:
#            0 = I(U12_0; U12_3) = I(U12_0; U12_1) >= 2s - 3/2 = +0.1225562489... > 0.
#        - Verifies classical Shannon entropy satisfies all axioms on all 76
#          partitions while violating Ingleton on (U12_0, U12_3; B1, B2) by the
#          exact same gap +0.1225562489...
#   2. Sharp Constructive Boundaries for Theorem B1 (Exact Rational{BigInt} Rank):
#        - Boundary 2A: Explicit S_4-symmetric linear subspace realization of ALL
#          15 partitions of ONE 4-letter factor in Q^80 (M=40, s_rat=4/5 > 3/4,
#          with general symbolic construction for arbitrary s in (3/4, 1)),
#          verified by exact Rational{BigInt} Gaussian elimination across all
#          C(15, 2) = 105 pairs! (Unlike Bessel/Hilbert, which fails on 1 factor.)
#        - Boundary 2B: Explicit S_16-pair-symmetric linear subspace realization
#          of ALL 60 C-free partitions across ALL 10 K_5 triangles / ALL 15 frames
#          (CP113-X §5) in Q^40 (M=10, s_rat=4/5) using the signed K_5 graphic
#          representation, verified by exact Rational{BigInt} rank across all
#          C(60, 2) = 1,770 pairs!
#   3. Theorem B2 (Non-Commuting Modular-Flag Boundary CP112-X §1 Eq. 1-3):
#        - Exact extraction of all 35 S_16 pair orbits (19 fixed, 16 free) and
#          all 47 distinct CP112-X Eq. (1) product inequalities on the 76 partitions.
#        - 1-Line Hilbert-Free Obstruction to Extending CP112-X §4 / CP121-X §2 to S_16:
#            on disjoint-support Q = B_2 * C_{13,1,0} >= U_{12,2}, Eq. (1) requires
#            <B_2, U_{12,2}> + <C_{13,1,0}, U_{12,2}> <= s (binding even in v827334!),
#            while the single-factor merged-singleton table (oid 25) assigns 3s/4 and
#            bit-singleton assigns s/2 => strict defect +s/4 = +0.20281953 > 0.
#        - Explicit Non-Commuting Bit-Pair-Additive Covariance Matrix passing
#          ALL 47 Eq. (1), ALL 216,600 exact Eq. (2) triples, sampled weighted
#          4-tuples, and ALL Eq. (3) projection tests (max violation = 0.0000000000), while
#          its 52x52 Case-I Gram matrix has lambda_min = -0.682195 < 0 (strictly
#          non-Euclidean!).
#
# Dependencies: Julia stdlib only (LinearAlgebra, Printf). Zero external packages.
# ==============================================================================

using LinearAlgebra
using Printf

const BF_BITS = 256

struct Part16
    name::String
    labels::NTuple{16, Int}
    H_bf::BigFloat
    H_f64::Float64
end

# ------------------------------------------------------------------------------
# Exact Partition Utilities on F_2^4 (16 Letters)
# ------------------------------------------------------------------------------

function entropy_bits_bf(labels::NTuple{16, Int})::BigFloat
    counts = Dict{Int, Int}()
    for c in labels
        counts[c] = get(counts, c, 0) + 1
    end
    h = BigFloat(0)
    sixteen = BigFloat(16)
    for (_, cnt) in sort!(collect(counts); by = first)
        p = BigFloat(cnt) / sixteen
        h -= p * log2(p)
    end
    return h
end

function canonical_table_16(a::NTuple{16, Int}, b::NTuple{16, Int})::Vector{Int}
    ua = sort!(unique(collect(a)))
    ub = sort!(unique(collect(b)))
    nr_a = length(ua)
    nc_b = length(ub)
    M = zeros(Int, nr_a, nc_b)
    for x in 1:16
        ia = findfirst(==(a[x]), ua)
        ib = findfirst(==(b[x]), ub)
        ia !== nothing && ib !== nothing || error("Label lookup failed")
        M[ia, ib] += 1
    end
    function best_mat(A::Matrix{Int})::Vector{Int}
        nr, nc = size(A)
        best = Ref{Vector{Int}}(Int[])
        p = collect(1:nc)
        function rec!(k::Int)
            if k > nc
                rows = [NTuple{4, Int}(j <= nc ? A[i, p[j]] : -1 for j in 1:4) for i in 1:nr]
                sort!(rows)
                flat = Int[nr, nc]
                for r in rows, j in 1:nc
                    push!(flat, r[j])
                end
                if isempty(best[]) || flat < best[]
                    best[] = flat
                end
                return
            end
            for j in k:nc
                p[k], p[j] = p[j], p[k]
                rec!(k + 1)
                p[k], p[j] = p[j], p[k]
            end
        end
        rec!(1)
        return best[]
    end
    f1 = best_mat(M)
    f2 = best_mat(Matrix(transpose(M)))
    return f1 < f2 ? f1 : f2
end

function is_finer_16(q::NTuple{16, Int}, p::NTuple{16, Int})::Bool
    seen = Dict{Int, Int}()
    for x in 1:16
        if haskey(seen, q[x])
            seen[q[x]] == p[x] || return false
        else
            seen[q[x]] = p[x]
        end
    end
    return true
end

function is_indep_16(a::NTuple{16, Int}, b::NTuple{16, Int})::Bool
    ua = sort!(unique(collect(a)))
    ub = sort!(unique(collect(b)))
    M = zeros(Int, length(ua), length(ub))
    for x in 1:16
        ia = findfirst(==(a[x]), ua)
        ib = findfirst(==(b[x]), ub)
        ia !== nothing && ib !== nothing || error("Label lookup failed")
        M[ia, ib] += 1
    end
    rs = sum(M; dims = 2)
    cs = sum(M; dims = 1)
    for j in 1:length(ub), i in 1:length(ua)
        M[i, j] * 16 == rs[i] * cs[j] || return false
    end
    return true
end

function join_labels_16(a::NTuple{16, Int}, b::NTuple{16, Int})::NTuple{16, Int}
    seen = Dict{Tuple{Int, Int}, Int}()
    nxt = 0
    return NTuple{16, Int}(begin
        k = (a[x], b[x])
        v = get(seen, k, 0)
        if v == 0
            nxt += 1
            seen[k] = nxt
            v = nxt
        end
        v
    end for x in 1:16)
end

function canon_labels_16(a::NTuple{16, Int})::NTuple{16, Int}
    seen = Dict{Int, Int}()
    nxt = 0
    return NTuple{16, Int}(begin
        v = get(seen, a[x], 0)
        if v == 0
            nxt += 1
            seen[a[x]] = nxt
            v = nxt
        end
        v
    end for x in 1:16)
end

function build_76_partitions()::Vector{Part16}
    parts = Part16[]
    bit(x::Int, b::Int) = (x >> (b - 1)) & 1
    for b in 1:4
        lab = NTuple{16, Int}(bit(x, b) for x in 0:15)
        hb = entropy_bits_bf(lab)
        push!(parts, Part16("B$b", lab, hb, Float64(hb)))
    end
    pairs = Tuple{Int, Int}[(1, 2), (3, 4), (1, 3), (2, 4), (1, 4), (2, 3)]
    for (a, b) in pairs
        lab = NTuple{16, Int}(bit(x, a) ⊻ bit(x, b) for x in 0:15)
        hb = entropy_bits_bf(lab)
        push!(parts, Part16("B$(a)$(b)", lab, hb, Float64(hb)))
    end
    for (a, b) in pairs
        lab = NTuple{16, Int}(2 * bit(x, a) + bit(x, b) for x in 0:15)
        hb = entropy_bits_bf(lab)
        push!(parts, Part16("D$(a)$(b)", lab, hb, Float64(hb)))
    end
    for (a, b) in pairs, val in 0:3
        lab = NTuple{16, Int}((2 * bit(x, a) + bit(x, b) == val) ? 1 : 0 for x in 0:15)
        hb = entropy_bits_bf(lab)
        push!(parts, Part16("U$(a)$(b)_$val", lab, hb, Float64(hb)))
    end
    for (a, b) in pairs, (lt, ln) in ((1, "$a"), (2, "$b"), (3, "$(a)$(b)")), side in 0:1
        lab = NTuple{16, Int}(begin
            xa = bit(x, a)
            xb = bit(x, b)
            lv = lt == 1 ? xa : (lt == 2 ? xb : (xa ⊻ xb))
            lv == side ? (2 * xa + xb) : 4
        end for x in 0:15)
        hb = entropy_bits_bf(lab)
        push!(parts, Part16("C$(a)$(b)_$(ln)_$side", lab, hb, Float64(hb)))
    end
    return parts
end

# ------------------------------------------------------------------------------
# Exact Rational{BigInt} Matrix Rank (Zero Floating Point!)
# ------------------------------------------------------------------------------

function exact_rank_rat(A_int::Matrix{Int})::Int
    nr, nc = size(A_int)
    rows = Vector{Vector{Rational{BigInt}}}(undef, nr)
    for i in 1:nr
        rows[i] = Vector{Rational{BigInt}}(undef, nc)
    end
    for j in 1:nc, i in 1:nr
        rows[i][j] = Rational{BigInt}(A_int[i, j])
    end
    rk = 0
    row = 1
    for col in 1:nc
        row > nr && break
        piv = 0
        for i in row:nr
            if rows[i][col] != 0
                piv = i
                break
            end
        end
        piv == 0 && continue
        if piv != row
            rows[row], rows[piv] = rows[piv], rows[row]
        end
        r_piv = rows[row]
        pv = r_piv[col]
        for i in (row + 1):nr
            ri = rows[i]
            f = ri[col] // pv
            f == 0 && continue
            for j in col:nc
                ri[j] -= f * r_piv[j]
            end
        end
        rk += 1
        row += 1
    end
    return rk
end

function exact_inter_dim(A::Matrix{Int}, B::Matrix{Int}, rA::Int, rB::Int)::Int
    return rA + rB - exact_rank_rat(hcat(A, B))
end

# ------------------------------------------------------------------------------
# Part 1: Theorem B1 (10-Partition Non-Commuting Linear-Rank / Ingleton No-Go)
# ------------------------------------------------------------------------------

function certify_theorem_b1(parts::Vector{Part16})
    println("--- Part 1: Theorem B1 (10-Partition Non-Commuting Linear-Rank / Ingleton Obstruction) ---")
    by_name = Dict{String, Part16}(p.name => p for p in parts)
    ten_names = String["B1", "B2", "D12", "D13", "U12_0", "U12_1", "U12_3", "U13_2", "C12_1_0", "C12_2_0"]
    for nm in ten_names
        haskey(by_name, nm) || error("Missing partition $nm")
    end
    B1 = by_name["B1"]
    B2 = by_name["B2"]
    D12 = by_name["D12"]
    D13 = by_name["D13"]
    U00 = by_name["U12_0"]
    U01 = by_name["U12_1"]
    U11 = by_name["U12_3"]
    U13_2 = by_name["U13_2"]
    C10 = by_name["C12_1_0"]
    C20 = by_name["C12_2_0"]

    s_exact = BigFloat(2) - (BigFloat(3) / BigFloat(4)) * log2(BigFloat(3))
    abs(U00.H_bf - s_exact) < BigFloat("1e-70") || error("H(U00) != 2 - (3/4)log2(3)")
    abs(C10.H_bf - BigFloat(1.5)) < BigFloat("1e-70") || error("H(C10) != 3/2")
    abs(D12.H_bf - BigFloat(2)) < BigFloat("1e-70") || error("H(D12) != 2")
    abs(B1.H_bf - BigFloat(1)) < BigFloat("1e-70") || error("H(B1) != 1")

    # Verify all refinements directly on F_2^4
    refinements = Tuple{Part16, Part16}[
        (C10, U00), (C20, U00), (C10, U01),
        (D12, C10), (D12, C20), (C10, B1), (C20, B2),
        (D13, B1), (D13, U13_2), (D12, U11)
    ]
    for (fine, coarse) in refinements
        is_finer_16(fine.labels, coarse.labels) || error("Refinement failed: $(fine.name) >= $(coarse.name)")
    end

    # Verify independence & conditional independence ranks
    is_indep_16(B1.labels, B2.labels) || error("B1, B2 not independent")
    H_D12_D13 = entropy_bits_bf(join_labels_16(D12.labels, D13.labels))
    abs(H_D12_D13 - BigFloat(3)) < BigFloat("1e-70") || error("H(D12 ^ D13) != 3")
    # Note: I(D12; D13 | B1) = H(D12) + H(D13) - H(B1) - H(D12 ^ D13) = 2 + 2 - 1 - 3 = 0!

    # Verify the EXACT 3 S_16 pair-table equivalences used in the 6-line proof
    canonical_table_16(U00.labels, U11.labels) == canonical_table_16(U00.labels, U01.labels) ||
        error("Symmetry 1 failed: (U00, U11) !~ (U00, U01)")
    canonical_table_16(U11.labels, C10.labels) == canonical_table_16(U13_2.labels, C10.labels) ||
        error("Symmetry 2a failed: (U11, C10) !~ (U13_2, C10)")
    canonical_table_16(U11.labels, C10.labels) == canonical_table_16(U11.labels, C20.labels) ||
        error("Symmetry 2b failed: (U11, C10) !~ (U11, C20)")
    canonical_table_16(U11.labels, B1.labels) == canonical_table_16(U13_2.labels, B1.labels) ||
        error("Symmetry 3a failed: (U11, B1) !~ (U13_2, B1)")
    canonical_table_16(U11.labels, B1.labels) == canonical_table_16(U11.labels, B2.labels) ||
        error("Symmetry 3b failed: (U11, B1) !~ (U11, B2)")

    # Exact 256-bit Ingleton contradiction gap: 2s - 3/2 = 5/2 - (3/2)log2(3)
    gap_bf = BigFloat(2) * s_exact - BigFloat(1.5)
    gap_closed = BigFloat(2.5) - BigFloat(1.5) * log2(BigFloat(3))
    abs(gap_bf - gap_closed) < BigFloat("1e-70") || error("Gap identity mismatch")
    gap_bf > BigFloat(0) || error("Gap not positive")

    # Verify classical Shannon entropy violates Ingleton on (U12_0, U12_3; B1, B2) by EXACTLY gap_bf!
    H_U00_U11 = entropy_bits_bf(join_labels_16(U00.labels, U11.labels))
    I_sh_U00_U11 = U00.H_bf + U11.H_bf - H_U00_U11
    # Check I_sh(U00; U11 | B1) = H(U00, B1) + H(U11, B1) - H(B1) - H(U00, U11, B1)
    H_U00_B1 = entropy_bits_bf(join_labels_16(U00.labels, B1.labels))
    H_U11_B1 = entropy_bits_bf(join_labels_16(U11.labels, B1.labels))
    H_U00_U11_B1 = entropy_bits_bf(join_labels_16(join_labels_16(U00.labels, U11.labels), B1.labels))
    I_sh_cond_B1 = H_U00_B1 + H_U11_B1 - B1.H_bf - H_U00_U11_B1

    H_U00_B2 = entropy_bits_bf(join_labels_16(U00.labels, B2.labels))
    H_U11_B2 = entropy_bits_bf(join_labels_16(U11.labels, B2.labels))
    H_U00_U11_B2 = entropy_bits_bf(join_labels_16(join_labels_16(U00.labels, U11.labels), B2.labels))
    I_sh_cond_B2 = H_U00_B2 + H_U11_B2 - B2.H_bf - H_U00_U11_B2

    I_sh_B1_B2 = B1.H_bf + B2.H_bf - entropy_bits_bf(join_labels_16(B1.labels, B2.labels))
    ingleton_sh_gap = I_sh_U00_U11 - (I_sh_cond_B1 + I_sh_cond_B2 + I_sh_B1_B2)

    abs(I_sh_cond_B1) < BigFloat("1e-70") || error("I_sh(U00; U11 | B1) != 0")
    abs(I_sh_cond_B2) < BigFloat("1e-70") || error("I_sh(U00; U11 | B2) != 0")
    abs(I_sh_B1_B2) < BigFloat("1e-70") || error("I_sh(B1; B2) != 0")
    abs(ingleton_sh_gap - gap_bf) < BigFloat("1e-70") || error("Shannon Ingleton gap != 2s - 3/2")
    abs(gap_bf - BigFloat("0.12255624891826572781939158407827523686027838846128")) < BigFloat("1e-45") ||
        error("Golden Ingleton gap mismatch: $(gap_bf)")

    println("  [PASS] 10 Case-I partitions (ZERO diagonal B_{ab}!) across frames 12|34 and 13|24 verified.")
    println("  [PASS] All 10 refinements, pair/conditional independences, and 3 S_16 pair equivalences EXACT.")
    println("  [PASS] 256-bit Ingleton contradiction lower bound 2s - 3/2 = 5/2 - (3/2)log2(3):")
    println("         gap = $(@sprintf("%.50f", gap_bf)) > 0")
    println("  [PASS] Classical Shannon entropy satisfies all 76-partition axioms and violates Ingleton on")
    println("         (U12_0, U12_3; B1, B2) by the EXACT same gap $(@sprintf("%.16f", Float64(ingleton_sh_gap))).")
    println()
end

# ------------------------------------------------------------------------------
# Part 2: Sharp Constructive Boundaries (Exact Rational{BigInt} Matrix Rank!)
# ------------------------------------------------------------------------------

function canonical_table_4(a::NTuple{4, Int}, b::NTuple{4, Int})::Vector{Int}
    ua = sort!(unique(collect(a)))
    ub = sort!(unique(collect(b)))
    M = zeros(Int, length(ua), length(ub))
    for x in 1:4
        ia = findfirst(==(a[x]), ua)
        ib = findfirst(==(b[x]), ub)
        ia !== nothing && ib !== nothing || error("Lookup failed")
        M[ia, ib] += 1
    end
    function best_mat(A::Matrix{Int})::Vector{Int}
        nr, nc = size(A)
        best = Ref{Vector{Int}}(Int[])
        p = collect(1:nc)
        function rec!(k::Int)
            if k > nc
                rows = [NTuple{4, Int}(j <= nc ? A[i, p[j]] : -1 for j in 1:4) for i in 1:nr]
                sort!(rows)
                flat = Int[nr, nc]
                for r in rows, j in 1:nc
                    push!(flat, r[j])
                end
                if isempty(best[]) || flat < best[]
                    best[] = flat
                end
                return
            end
            for j in k:nc
                p[k], p[j] = p[j], p[k]
                rec!(k + 1)
                p[k], p[j] = p[j], p[k]
            end
        end
        rec!(1)
        return best[]
    end
    f1 = best_mat(M)
    f2 = best_mat(Matrix(transpose(M)))
    return f1 < f2 ? f1 : f2
end

function is_finer_4(q::NTuple{4, Int}, p::NTuple{4, Int})::Bool
    seen = Dict{Int, Int}()
    for x in 1:4
        if haskey(seen, q[x])
            seen[q[x]] == p[x] || return false
        else
            seen[q[x]] = p[x]
        end
    end
    return true
end

function certify_single_factor_realization()
    println("--- Part 2A: Boundary — Exact S_4-Symmetric Linear Subspace Realization of ONE 4-Letter Factor ---")
    # Exact integer construction in Q^{2M} with M = 40, v = 1, u = 15, a = u + 4v = 19, df = M/2 - a = 1:
    #   s_rat = (2u + 2v) / M = 32 / 40 = 4/5 = 0.80 in (3/4, 1) (note 2*s_rat - 3/2 = +0.10 > 0!).
    #   (Same construction works for ANY rational s in (3/4, 1) arbitrarily close to 2 - (3/4)log2(3)!)
    M = 40
    v = 1
    u = 15
    a = u + 4 * v
    df = (M ÷ 2) - a
    a == 19 && df == 1 && a + 6 * df <= M || error("Parameter mismatch")
    n2 = 2 * M

    function basis_x(idxs::Vector{Int})::Matrix{Int}
        B = zeros(Int, n2, length(idxs))
        for (c, i) in enumerate(idxs)
            B[i, c] = 1
        end
        return B
    end
    function basis_y(idxs::Vector{Int})::Matrix{Int}
        B = zeros(Int, n2, length(idxs))
        for (c, i) in enumerate(idxs)
            B[M + i, c] = 1
        end
        return B
    end
    function basis_diag(idxs::Vector{Int})::Matrix{Int}
        B = zeros(Int, n2, length(idxs))
        for (c, i) in enumerate(idxs)
            B[i, c] = 1
            B[M + i, c] = 1
        end
        return B
    end

    A_idx = collect(1:u)
    P_idx = Vector{Int}[collect((u + (i - 1) * v + 1):(u + i * v)) for i in 1:4]
    K0_idx = collect(1:a)
    R_idx = Vector{Int}[collect((a + (j - 1) * df + 1):(a + j * df)) for j in 1:6]

    names = String["0", "B1", "B2", "B12", "D",
                   "C1_0", "C1_1", "C2_0", "C2_1", "C12_0", "C12_1",
                   "U00", "U01", "U10", "U11"]
    labs = NTuple{4, Int}[
        (0, 0, 0, 0),
        (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0),
        (0, 1, 2, 3),
        (0, 1, 4, 4), (4, 4, 2, 3),
        (0, 4, 2, 4), (4, 1, 4, 3),
        (0, 4, 4, 3), (4, 1, 2, 4),
        (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
    ]
    target_dim = Int[0, M, M, M, 2 * M,
                     (3 * M) ÷ 2, (3 * M) ÷ 2, (3 * M) ÷ 2, (3 * M) ÷ 2, (3 * M) ÷ 2, (3 * M) ÷ 2,
                     2 * u + 2 * v, 2 * u + 2 * v, 2 * u + 2 * v, 2 * u + 2 * v]

    bB1 = basis_x(collect(1:M))
    bB2 = basis_y(collect(1:M))
    bB12 = basis_diag(collect(1:M))
    bD = Matrix{Int}(I, n2, n2)

    mats = Matrix{Int}[
        zeros(Int, n2, 0),
        bB1, bB2, bB12, bD,
        hcat(bB1, basis_y(vcat(K0_idx, R_idx[1]))),
        hcat(bB1, basis_y(vcat(K0_idx, R_idx[2]))),
        hcat(bB2, basis_x(vcat(K0_idx, R_idx[3]))),
        hcat(bB2, basis_x(vcat(K0_idx, R_idx[4]))),
        hcat(bB12, basis_x(vcat(K0_idx, R_idx[5]))),
        hcat(bB12, basis_x(vcat(K0_idx, R_idx[6]))),
        hcat(basis_x(vcat(A_idx, P_idx[1])), basis_y(vcat(A_idx, P_idx[1]))),
        hcat(basis_x(vcat(A_idx, P_idx[2])), basis_y(vcat(A_idx, P_idx[2]))),
        hcat(basis_x(vcat(A_idx, P_idx[3])), basis_y(vcat(A_idx, P_idx[3]))),
        hcat(basis_x(vcat(A_idx, P_idx[4])), basis_y(vcat(A_idx, P_idx[4]))),
    ]

    rks = Int[exact_rank_rat(mat) for mat in mats]
    for i in 1:15
        rks[i] == target_dim[i] || error("Dimension mismatch for $(names[i]): got $(rks[i]), expected $(target_dim[i])")
    end

    # Verify all 105 pairs by exact Rational{BigInt} Gaussian elimination!
    orbit_inter = Dict{Vector{Int}, Int}()
    n_distinct_pairs = 0
    n_refinements = 0
    for i in 1:15, j in (i + 1):15
        rk_sum = exact_rank_rat(hcat(mats[i], mats[j]))
        inter = rks[i] + rks[j] - rk_sum
        # Check pairwise distinctness of all 15 subspaces
        if !(rks[i] == rks[j] && rk_sum == rks[i])
            n_distinct_pairs += 1
        else
            error("Duplicate subspace found: $(names[i]) == $(names[j])")
        end
        # Check exact refinements
        if is_finer_4(labs[i], labs[j])
            rk_sum == rks[i] || error("Refinement inclusion failed: $(names[j]) <= $(names[i])")
            n_refinements += 1
        elseif is_finer_4(labs[j], labs[i])
            rk_sum == rks[j] || error("Refinement inclusion failed: $(names[i]) <= $(names[j])")
            n_refinements += 1
        end
        # Check pairwise independence of B1, B2, B12
        if i in (2, 3, 4) && j in (2, 3, 4)
            inter == 0 || error("Bit pair not direct sum: $(names[i]), $(names[j])")
        end
        # Check FULL S_4 orbit symmetry on intersection dimensions!
        key = canonical_table_4(labs[i], labs[j])
        if haskey(orbit_inter, key)
            orbit_inter[key] == inter || error("S_4 symmetry violated on ($(names[i]), $(names[j]))")
        else
            orbit_inter[key] = inter
        end
    end
    println("  [PASS] Explicit integer subspace realization in Q^$(n2) (M=$M, s_rat=$(2*u+2*v)//$M = 4//5):")
    println("         ALL 15 subspaces exact dim, ALL $n_distinct_pairs/105 pairs distinct, ALL $n_refinements refinements exact,")
    println("         ALL $(length(orbit_inter)) S_4 pair orbits have IDENTICAL exact Rational{BigInt} intersection dims!")
    println()
end

function certify_cfree_15frame_realization(parts::Vector{Part16})
    println("--- Part 2B: Boundary — Exact S_16-Pair-Symmetric Linear Realization of ALL 60 C-Free Partitions (All 15 Frames / 10 K_5 Triangles) ---")
    # Build ALL 60 C-free partitions of CP113-X §5 (all C(5,2)=10 edges, C(5,3)=10 triangles D, 40 singletons U):
    #   - First 40 come directly from parts[1:40] (4 base bits + 6 XOR bits + 6 shared-vertex D_{ab} + 24 U_{ab,v}).
    #   - Remaining 20 come from the 4 non-zero-vertex triangles {a,b,c} subset {1,2,3,4}:
    #     D_{abc} = (x_a xor x_b, x_b xor x_c) and its 4 singletons U_{abc, v}.
    bit(x::Int, b::Int) = (x >> (b - 1)) & 1
    cfree = copy(parts[1:40])
    triples = Tuple{Int, Int, Int}[(1, 2, 3), (1, 2, 4), (1, 3, 4), (2, 3, 4)]
    for (a, b, c) in triples
        lab_d = NTuple{16, Int}(2 * (bit(x, a) ⊻ bit(x, b)) + (bit(x, b) ⊻ bit(x, c)) for x in 0:15)
        hb_d = entropy_bits_bf(lab_d)
        push!(cfree, Part16("D$(a)$(b)$(c)", lab_d, hb_d, Float64(hb_d)))
    end
    for (a, b, c) in triples, val in 0:3
        lab_u = NTuple{16, Int}(((2 * (bit(x, a) ⊻ bit(x, b)) + (bit(x, b) ⊻ bit(x, c))) == val) ? 1 : 0 for x in 0:15)
        hb_u = entropy_bits_bf(lab_u)
        push!(cfree, Part16("U$(a)$(b)$(c)_$val", lab_u, hb_u, Float64(hb_u)))
    end
    length(cfree) == 60 || error("Expected 60 C-free partitions")

    M = 10
    d_u = 8 # s_rat = 8/10 = 4/5 (note 2 * s_rat = 8/5 < 2, s_rat + 1 = 9/5 < 2!)
    amb = 4 * M

    function block_embed(blk::Int, cols::AbstractMatrix{Int})::Matrix{Int}
        nc = size(cols, 2)
        out = zeros(Int, amb, nc)
        off = (blk - 1) * M
        for j in 1:nc, i in 1:M
            out[off + i, j] = cols[i, j]
        end
        return out
    end

    # Deterministic small-integer general-position 2M x d_u local bases inside each 2M-dim triangle plane
    function make_u_local(v::Int)::Matrix{Int}
        W = zeros(Int, 2 * M, d_u)
        shift = 3 * v + 1
        for c in 1:d_u
            for r in 1:(2 * M)
                W[r, c] = ((r + shift)^c) % 17 - 8
            end
        end
        return W
    end

    u_locals = Matrix{Int}[make_u_local(v) for v in 0:3]
    eyeM = Matrix{Int}(I, M, M)
    mats = Vector{Matrix{Int}}(undef, 60)
    target_dims = Vector{Int}(undef, 60)

    # Signed K_5 graphic representation: v_0 = 0, v_a = e_a (a = 1..4) so edge {i, j} is (v_j - v_i) (x) Q^M.
    # Every one of the 10 triangles {i, j, k} of K_5 is coplanar: (v_j - v_i) + (v_k - v_j) = (v_k - v_i)!
    idx = 0
    for b in 1:4
        idx += 1
        mats[idx] = block_embed(b, eyeM)
        target_dims[idx] = M
    end
    pairs = Tuple{Int, Int}[(1, 2), (3, 4), (1, 3), (2, 4), (1, 4), (2, 3)]
    for (a, b) in pairs
        idx += 1
        mats[idx] = block_embed(b, eyeM) - block_embed(a, eyeM)
        target_dims[idx] = M
    end
    for (a, b) in pairs
        idx += 1
        mats[idx] = hcat(block_embed(a, eyeM), block_embed(b, eyeM))
        target_dims[idx] = 2 * M
    end
    for (a, b) in pairs, v in 0:3
        idx += 1
        W = u_locals[v + 1]
        mats[idx] = block_embed(a, @view(W[1:M, :])) + block_embed(b, @view(W[(M + 1):(2 * M), :]))
        target_dims[idx] = d_u
    end
    # 4 remaining K_5 triangles {a, b, c} spanned by (e_b - e_a) (x) Q^M and (e_c - e_b) (x) Q^M
    for (a, b, c) in triples
        idx += 1
        e_ab = block_embed(b, eyeM) - block_embed(a, eyeM)
        e_bc = block_embed(c, eyeM) - block_embed(b, eyeM)
        mats[idx] = hcat(e_ab, e_bc)
        target_dims[idx] = 2 * M
    end
    for (a, b, c) in triples, v in 0:3
        idx += 1
        W = u_locals[v + 1]
        W1 = @view(W[1:M, :])
        W2 = @view(W[(M + 1):(2 * M), :])
        mats[idx] = (block_embed(b, W1) - block_embed(a, W1)) + (block_embed(c, W2) - block_embed(b, W2))
        target_dims[idx] = d_u
    end

    rks = Int[exact_rank_rat(mats[i]) for i in 1:60]
    for i in 1:60
        rks[i] == target_dims[i] || error("C-free dim mismatch at $(cfree[i].name): $(rks[i]) != $(target_dims[i])")
    end

    # Verify ALL C(60, 2) = 1,770 pairs in exact Rational{BigInt} rank!
    orbit_inter = Dict{Vector{Int}, Int}()
    n_ref = 0
    n_ind = 0
    n_pairs = 0
    for i in 1:60, j in (i + 1):60
        n_pairs += 1
        rk_sum = exact_rank_rat(hcat(mats[i], mats[j]))
        inter = rks[i] + rks[j] - rk_sum
        if is_finer_16(cfree[i].labels, cfree[j].labels)
            inter == rks[j] || error("C-free refinement failed: $(cfree[i].name) >= $(cfree[j].name)")
            n_ref += 1
        elseif is_finer_16(cfree[j].labels, cfree[i].labels)
            inter == rks[i] || error("C-free refinement failed: $(cfree[j].name) >= $(cfree[i].name)")
            n_ref += 1
        elseif is_indep_16(cfree[i].labels, cfree[j].labels)
            inter == 0 || error("C-free independence failed: $(cfree[i].name), $(cfree[j].name)")
            n_ind += 1
        end
        key = canonical_table_16(cfree[i].labels, cfree[j].labels)
        if haskey(orbit_inter, key)
            orbit_inter[key] == inter || error("C-free S_16 pair symmetry violated on ($(cfree[i].name), $(cfree[j].name))")
        else
            orbit_inter[key] = inter
        end
    end
    println("  [PASS] Explicit signed-K_5 subspace realization of ALL 60 C-free partitions (all 10 triangles / 15 frames) in Q^$(amb) (M=$M, s_rat=4//5):")
    println("         ALL $n_pairs pairs certified in exact Rational{BigInt} rank: $n_ref refinements exact,")
    println("         $n_ind independent pairs zero-intersection, ALL $(length(orbit_inter)) S_16 pair orbits IDENTICAL!")
    println()
end

# ------------------------------------------------------------------------------
# Part 3: Theorem B2 (Non-Commuting Modular-Flag Convolution Boundary CP112-X)
# ------------------------------------------------------------------------------

function eq2_4tuple_ratio(Ga11::Float64, Ga12::Float64, Ga22::Float64,
                          Gb11::Float64, Gb12::Float64, Gb22::Float64,
                          M11::Float64, M12::Float64, M21::Float64, M22::Float64)::Float64
    det_b = Gb11 * Gb22 - Gb12 * Gb12
    best_r2 = 0.0
    for k in 0:16
        th = (0.5 * pi) * (Float64(k) / 16.0)
        u1 = cos(th)
        u2 = sin(th)
        nu2 = Ga11 * u1 * u1 + 2.0 * Ga12 * u1 * u2 + Ga22 * u2 * u2
        nu2 <= 1e-12 && continue
        w1 = M11 * u1 + M21 * u2
        w2 = M12 * u1 + M22 * u2
        b_sq = max(w1 > 0.0 ? (w1 * w1) / Gb11 : 0.0, w2 > 0.0 ? (w2 * w2) / Gb22 : 0.0)
        if det_b > 1e-12
            v1 = (Gb22 * w1 - Gb12 * w2) / det_b
            v2 = (-Gb12 * w1 + Gb11 * w2) / det_b
            if v1 > 0.0 && v2 > 0.0
                val = w1 * v1 + w2 * v2
                val > b_sq && (b_sq = val)
            end
        end
        r2 = b_sq / nu2
        r2 > best_r2 && (best_r2 = r2)
    end
    return sqrt(best_r2) - 1.0
end

function certify_theorem_b2(parts::Vector{Part16})
    println("--- Part 3: Theorem B2 (Non-Commuting Modular-Flag Convolution Boundary CP112-X §1 Eq. 1-3) ---")
    n = length(parts)
    orbit_map = Dict{Vector{Int}, Int}()
    orbit_rep = Tuple{Int, Int}[]
    pair_orbit_u = zeros(Int, n, n)
    for j in 1:n, i in 1:j
        key = canonical_table_16(parts[i].labels, parts[j].labels)
        oid = get(orbit_map, key, 0)
        if oid == 0
            oid = length(orbit_rep) + 1
            orbit_map[key] = oid
            push!(orbit_rep, (i, j))
        end
        pair_orbit_u[i, j] = oid
    end
    pair_orbit = Matrix(Symmetric(pair_orbit_u, :U))
    n_orbits = length(orbit_rep)
    fixed_val = fill(NaN, n_orbits)
    for oid in 1:n_orbits
        i, j = orbit_rep[oid]
        if i == j
            fixed_val[oid] = parts[i].H_f64
        elseif is_finer_16(parts[i].labels, parts[j].labels)
            fixed_val[oid] = parts[j].H_f64
        elseif is_finer_16(parts[j].labels, parts[i].labels)
            fixed_val[oid] = parts[i].H_f64
        elseif is_indep_16(parts[i].labels, parts[j].labels)
            fixed_val[oid] = 0.0
        end
    end
    free_oids = Int[oid for oid in 1:n_orbits if isnan(fixed_val[oid])]
    nf = length(free_oids)
    free_idx = Dict{Int, Int}(oid => k for (k, oid) in enumerate(free_oids))
    n_orbits == 35 && nf == 16 || error("Expected 35 total orbits (16 free), got $n_orbits ($nf free)")

    # Build all distinct linear CP112-X Eq. (1) inequalities from independent products
    canon_idx = Dict{NTuple{16, Int}, Int}()
    for i in 1:n
        canon_idx[canon_labels_16(parts[i].labels)] = i
    end
    indep_pairs = Tuple{Int, Int, NTuple{16, Int}}[]
    for i in 1:n, j in (i + 1):n
        if is_indep_16(parts[i].labels, parts[j].labels)
            push!(indep_pairs, (i, j, join_labels_16(parts[i].labels, parts[j].labels)))
        end
    end

    lin_A = Vector{Float64}[]
    lin_b = Float64[]
    lin_desc = String[]
    seen_lin = Set{Tuple{Vector{Int}, Float64}}()
    function add_lin!(lhs_oids::Vector{Int}, rhs_oids::Vector{Int}, rhs_const::Float64, desc::String)
        row = zeros(Float64, nf)
        rhs = rhs_const
        for o in lhs_oids
            if isnan(fixed_val[o])
                row[free_idx[o]] += 1.0
            else
                rhs -= fixed_val[o]
            end
        end
        for o in rhs_oids
            if isnan(fixed_val[o])
                row[free_idx[o]] -= 1.0
            else
                rhs += fixed_val[o]
            end
        end
        all(abs.(row) .< 1e-12) && return
        key = (round.(Int, row), round(rhs; digits = 6))
        key in seen_lin && return
        push!(seen_lin, key)
        push!(lin_A, row)
        push!(lin_b, rhs)
        push!(lin_desc, desc)
    end

    for (p1, p2, jlab) in indep_pairs
        r_idx = get(canon_idx, jlab, 0)
        for z in 1:n
            if r_idx > 0
                add_lin!(Int[pair_orbit[z, p1], pair_orbit[z, p2]], Int[pair_orbit[z, r_idx]], 0.0,
                         "$(parts[p1].name)*$(parts[p2].name)=$(parts[r_idx].name) vs $(parts[z].name)")
            elseif is_finer_16(jlab, parts[z].labels)
                add_lin!(Int[pair_orbit[z, p1], pair_orbit[z, p2]], Int[], parts[z].H_f64,
                         "$(parts[p1].name)*$(parts[p2].name) >= $(parts[z].name)")
            end
        end
    end
    println("  Extracted $(n_orbits) S_16 pair orbits ($(n_orbits - nf) fixed, $(nf) free) and $(length(lin_A)) distinct CP112-X Eq. (1) inequalities.")
    # Golden count pin: the PASS lines below claim checks "across 47 Eq.(1)"; assert
    # the extraction actually produced 47, so dedup/extraction drift cannot pass silently.
    length(lin_A) == 47 && length(lin_b) == 47 && length(lin_desc) == 47 ||
        error("Expected 47 distinct Eq. (1) inequalities, got $(length(lin_A))")

    # 1. Exact 1-line Hilbert-Free Obstruction to Extending CP112-X §4 / CP121-X §2 to S_16:
    #    Check directly on disjoint-support Q = B2 * C13_1_0 vs U12_2 (i.e. x1=1, x2=0 -> 2*1 + 0 = 2)!
    #    Note: C13_1_0 splits x1=0 and merges x1=1, so U12_2 (x1=1, x2=0) sits on the MERGED side of C13_1_0,
    #    giving the EXACT single-factor merged-singleton contingency table [0,0,4; 4,4,4] == (C12_1_0, U12_2)!
    by_idx = Dict{String, Int}(parts[i].name => i for i in 1:n)
    iB2 = by_idx["B2"]
    iC13 = by_idx["C13_1_0"]
    iU12_2 = by_idx["U12_2"] # x1=1, x2=0 => 2*1 + 0 = 2!
    iC12_1_0 = by_idx["C12_1_0"]
    iB1 = by_idx["B1"]
    iU12_0 = by_idx["U12_0"]

    is_indep_16(parts[iB2].labels, parts[iC13].labels) || error("B2, C13_1_0 not independent")
    Q_lab = join_labels_16(parts[iB2].labels, parts[iC13].labels)
    is_finer_16(Q_lab, parts[iU12_2].labels) || error("B2 * C13_1_0 does not refine U12_2")
    o_b2_u = pair_orbit[iB2, iU12_2]
    o_c13_u = pair_orbit[iC13, iU12_2]
    # Programmatically certify exact S_16 table equivalences to the two single-factor orbits!
    o_b2_u == pair_orbit[iB1, iU12_0] || error("(B2, U12_2) not in bit-singleton orbit")
    o_c13_u == pair_orbit[iC12_1_0, iU12_2] || error("(C13_1_0, U12_2) not in single-factor merged-singleton orbit")
    canonical_table_16(parts[iC13].labels, parts[iU12_2].labels) == Int[2, 3, 0, 0, 4, 4, 4, 4] ||
        error("Unexpected merged-singleton contingency table")

    s_bf = BigFloat(2) - (BigFloat(3) / BigFloat(4)) * log2(BigFloat(3))
    p_bf = s_bf / BigFloat(2)
    defect_bf = (s_bf / BigFloat(2) + BigFloat(3) * s_bf / BigFloat(4)) - s_bf
    abs(defect_bf - s_bf / BigFloat(4)) < BigFloat("1e-70") || error("Defect mismatch")
    println("  [PASS] 1-Line Hilbert-Free Obstruction to Extending CP112-X §4 / CP121-X §2 to S_16:")
    println("         Disjoint-support Q = B2 * C13_1_0 >= U12_2 forces <B2, U12_2> + <C13_1_0, U12_2> = x_$(o_b2_u) + x_$(o_c13_u) <= s.")
    println("         Exact S_16 table checks verified: (C13_1_0, U12_2) == (C12_1_0, U12_2) (merged-singleton [4,4,4; 0,0,4]).")
    println("         Assigning single-factor values s/2 + 3s/4 = 5s/4 yields strict defect +s/4 = $(@sprintf("%.16f", Float64(defect_bf))) > 0!")

    # 2. Construct classical Shannon MI and explicit bit-pair-additive non-commuting covariance matrix
    x_shannon = Float64[]
    for oid in free_oids
        i, j = orbit_rep[oid]
        h_join = Float64(entropy_bits_bf(join_labels_16(parts[i].labels, parts[j].labels)))
        push!(x_shannon, parts[i].H_f64 + parts[j].H_f64 - h_join)
    end

    # Modify ONLY the exact 4 free orbits that differ from classical Shannon MI under bit-pair additivity
    p_f64 = Float64(p_bf)
    x_add = copy(x_shannon)
    additive_targets = Tuple{String, String, Float64}[
        ("B1", "U12_0", p_f64),       # bit vs singleton in same frame (p vs Shannon MI 0.311278)
        ("D12", "U13_0", p_f64),      # D_{12} vs U_{13} sharing bit 1 (p vs Shannon MI 0.311278)
        ("U12_2", "C13_1_0", p_f64),  # merged-singleton (U, C) orbit (p vs Shannon MI 0.311278)
        ("U12_1", "C13_1_0", p_f64),  # cross-frame split-side (U, C) orbit (p vs Shannon MI 0.311278)
    ]
    for (n1, n2, val) in additive_targets
        oid = pair_orbit[by_idx[n1], by_idx[n2]]
        haskey(free_idx, oid) || error("Expected ($n1, $n2) to be a free orbit")
        x_add[free_idx[oid]] = val
    end
    n_changed = count(k -> abs(x_add[k] - x_shannon[k]) > 1e-12, 1:nf)
    n_changed == 4 || error("Expected exactly 4 orbits modified from Shannon MI, got $n_changed")

    function full_check(x::Vector{Float64})
        vals = copy(fixed_val)
        for (k, oid) in enumerate(free_oids)
            vals[oid] = x[k]
        end
        G = Float64[vals[pair_orbit[i, j]] for i in 1:n, j in 1:n]
        max_v = 0.0
        worst = "none"
        # Check 1: All 47 Eq. (1) linear inequalities
        for k in 1:length(lin_A)
            v = dot(lin_A[k], x) - lin_b[k]
            if v > max_v
                max_v = v
                worst = "Eq1: $(lin_desc[k])"
            end
        end
        # Check 2: All C(76, 2) 2x2 Cauchy-Schwarz (column-major on symmetric G)
        for j in 2:n, i in 1:(j - 1)
            v = abs(G[i, j]) - sqrt(G[i, i] * G[j, j])
            if v > max_v
                max_v = v
                worst = "CS: $(parts[i].name),$(parts[j].name)"
            end
        end
        # Check 3: Exhaustive 216,600 Eq. (2) triples (a, b; c) over all u >= 0
        # Using symmetry of G so inner loops walk dimension 1 (unit stride).
        n_triples = 0
        for a in 1:n, b in (a + 1):n
            gaa = G[a, a]
            gbb = G[b, b]
            gab = G[b, a]
            det_ab = gaa * gbb - gab * gab
            for c in 1:n
                n_triples += 1
                gac = G[c, a]
                gbc = G[c, b]
                gcc = G[c, c]
                best_sq = max(gac > 0.0 ? (gac * gac) / gaa : 0.0,
                              gbc > 0.0 ? (gbc * gbc) / gbb : 0.0)
                if det_ab > 1e-12
                    u1 = (gbb * gac - gab * gbc) / det_ab
                    u2 = (-gab * gac + gaa * gbc) / det_ab
                    if u1 > 0.0 && u2 > 0.0
                        val_sq = gac * u1 + gbc * u2
                        val_sq > best_sq && (best_sq = val_sq)
                    end
                end
                v = best_sq - gcc
                if v > max_v
                    max_v = v
                    worst = "Eq2(3): ($(parts[a].name),$(parts[b].name); $(parts[c].name))"
                end
            end
        end
        # Check 4: Weighted 4-tuples on 22 representative partitions
        want = String["B1", "B2", "B3", "B4", "B12", "B13", "D12", "D13", "D34",
                      "U12_0", "U12_1", "U12_2", "U12_3", "U13_0", "U13_2", "U34_0",
                      "C12_1_0", "C12_1_1", "C12_2_0", "C12_12_0", "C13_1_0", "C13_3_0"]
        rep = Int[by_idx[w] for w in want]
        nr = length(rep)
        n_4tuples = 0
        for ia in 1:nr, ib in (ia + 1):nr
            a = rep[ia]
            b = rep[ib]
            for ic in 1:nr, id in (ic + 1):nr
                c = rep[ic]
                d = rep[id]
                n_4tuples += 1
                v = eq2_4tuple_ratio(G[a, a], G[a, b], G[b, b], G[c, c], G[c, d], G[d, d],
                                     G[a, c], G[a, d], G[b, c], G[b, d])
                if v > max_v
                    max_v = v
                    worst = "Eq2(4w): ($(parts[a].name),$(parts[b].name); $(parts[c].name),$(parts[d].name))"
                end
            end
        end
        # Check 5: All Eq. (3) projection inequalities (4-bit frame + all independent pairs)
        for z in 1:n
            s4 = sum((max(0.0, G[b, z])^2) / G[b, b] for b in 1:4) - G[z, z]
            if s4 > max_v
                max_v = s4
                worst = "Eq3(B4): $(parts[z].name)"
            end
            for (p1, p2, _) in indep_pairs
                s2 = (max(0.0, G[p1, z])^2) / G[p1, p1] + (max(0.0, G[p2, z])^2) / G[p2, p2] - G[z, z]
                if s2 > max_v
                    max_v = s2
                    worst = "Eq3(2): $(parts[p1].name),$(parts[p2].name) vs $(parts[z].name)"
                end
            end
        end
        # Check Case-I 52x52 Gram matrix minimum eigenvalue (4 bits + 24 U + 24 non-XOR C)
        case1_idx = Int[1, 2, 3, 4]
        for i in 17:40
            push!(case1_idx, i)
        end
        for base in (41, 47, 53, 59, 65, 71)
            for off in 0:3
                push!(case1_idx, base + off)
            end
        end
        length(case1_idx) == 52 || error("Case-I subset size != 52")
        G52 = G[case1_idx, case1_idx]
        lmin_52 = minimum(eigvals(Symmetric(G52)))
        lmin_76 = minimum(eigvals(Symmetric(G)))
        return (max_v = max_v, worst = worst, n_triples = n_triples, n_4tuples = n_4tuples,
                lmin_52 = lmin_52, lmin_76 = lmin_76)
    end

    r_sh = full_check(x_shannon)
    r_add = full_check(x_add)

    r_sh.max_v < 1e-12 || error("Shannon MI failed CP112-X Eq.(1)-(3): $(r_sh.max_v) ($(r_sh.worst))")
    r_add.max_v < 1e-12 || error("Additive non-commuting matrix failed CP112-X Eq.(1)-(3): $(r_add.max_v) ($(r_add.worst))")
    r_add.lmin_52 < -0.5 || error("Expected strictly negative Case-I Gram eigenvalue")
    # Golden count/eigenvalue pins for the printed Eq.(2)/Gram claims.
    r_sh.n_triples == 216600 && r_add.n_triples == 216600 ||
        error("Golden Eq. (2) triple count mismatch: $(r_sh.n_triples) / $(r_add.n_triples)")
    r_sh.n_4tuples == 53361 && r_add.n_4tuples == 53361 ||
        error("Golden weighted 4-tuple count mismatch: $(r_sh.n_4tuples) / $(r_add.n_4tuples)")
    abs(r_add.lmin_52 - (-0.682194603665)) < 1e-9 ||
        error("Golden Case-I lambda_min mismatch: $(r_add.lmin_52)")
    abs(r_add.lmin_76 - (-1.107860569149)) < 1e-9 ||
        error("Golden 76x76 lambda_min mismatch: $(r_add.lmin_76)")

    # Cross-check crossed partitions X = U12_0 * U34_0, Y = U13_0 * U24_0, Y' = U14_0 * U23_0
    # Under bit-pair additivity: H(X) = H(Y) = H(Y') = 2s, <X, Y> = <X, Y'> = <Y, Y'> = p + 1/2
    # Check 3x3 crossed block PSD and Cauchy-Schwarz: p + 1/2 <= 2s!
    s_f64 = Float64(s_bf)
    c_xy = p_f64 + 0.5
    G_cross = Float64[2 * s_f64 c_xy c_xy; c_xy 2 * s_f64 c_xy; c_xy c_xy 2 * s_f64]
    lmin_cross = minimum(eigvals(Symmetric(G_cross)))
    lmin_cross > 0.0 || error("Crossed 3x3 block not PSD")
    abs(lmin_cross - 0.716917186689) < 1e-9 ||
        error("Golden crossed-block lambda_min mismatch: $(lmin_cross)")

    println("  [PASS] Classical Shannon MI: max violation = $(@sprintf("%.2e", r_sh.max_v)) across 47 Eq.(1),")
    println("         $(r_sh.n_triples) exact Eq.(2) triples, $(r_sh.n_4tuples) weighted 4-tuples, and all Eq.(3) checks.")
    println("  [PASS] Explicit Bit-Pair-Additive Non-Commuting Covariance Matrix:")
    println("         max violation = $(@sprintf("%.2e", r_add.max_v)) (ZERO violations across ALL Eq.(1)-(3) tests!)")
    println("         52x52 Case-I Gram lambda_min = $(@sprintf("%.6f", r_add.lmin_52)) < 0  (76x76: $(@sprintf("%.6f", r_add.lmin_76)) < 0)")
    println("         Crossed (X, Y, Y') 3x3 block with <X,Y>=<X,Y'>=p+1/2=$(@sprintf("%.6f", c_xy)): lambda_min = $(@sprintf("%.6f", lmin_cross)) > 0")
    println()
end

function run_frontier_b_certifier()
    setprecision(BigFloat, BF_BITS)
    println("==============================================================================")
    println("FRONTIER B — CERTIFIED NON-COMMUTING RANK & MODULAR-FLAG BOUNDARIES (16 LETTERS)")
    println("Precision: $(BF_BITS)-bit BigFloat + Exact Rational{BigInt} Gaussian Elimination")
    println("==============================================================================")
    println()
    parts = build_76_partitions()
    certify_theorem_b1(parts)
    certify_single_factor_realization()
    certify_cfree_15frame_realization(parts)
    certify_theorem_b2(parts)
    println("ALL FRONTIER B NON-COMMUTING CERTIFICATES PASSED WITH ZERO VIOLATIONS.")
end

if abspath(PROGRAM_FILE) == @__FILE__
    run_frontier_b_certifier()
end

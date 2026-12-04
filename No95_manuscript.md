---
title: "Sharp Limits of Row-XOR Swizzling: Minimal Affine Access Obstructions, Quadratic Layouts, and GPU Microbenchmarks"
author: "Ryutaro Yonezu"
date: "Research No.95 | v1.0 | 2026-12-04"
---

**NOVELTY INCONCLUSIVE · REFERENCES PARTIAL · NOT HUMAN PEER REVIEWED**

**DOI:** https://doi.org/10.5281/zenodo.24834241

# Abstract
We study a fixed logical-coordinate model of shared-memory bank groups with eight aligned 16-byte blocks per row. For four rows and full 128-bit affine phases (eight distinct logical blocks per phase), three phases are necessary and sufficient to separate row-wise XOR translations from arbitrary row bijections in zero-conflict feasibility. The lower bound is a finite exhaustive classification of 620 affine phases and 191,890 unordered pairs, supported by an elementary obstruction for 168 incompatible pairs. No two distinct phases in this fixed model separate the classes even in minimum summed duplicate excess (the 168 incompatible pairs have constant E=4 for every row bijection). A particular three-phase instance has minimum duplicate excess 4 under row-wise XOR and 0 under a quadratic bank-group map. Its minimum F2 algebraic degree among row-bijective maps achieving zero is two. These are model-specific statements, not claims about all GPU swizzles. Alternate non-XOR solutions exist. On one GTX 1070, a controlled dependent-load loop displayed about two fewer cycles per iteration on the distinguishing phase; a temporally separated same-device run reproduced that difference. Earlier elapsed-kernel experiments are not valid repeated-load measurements: SASS inspection shows that their shared loads were hoisted outside the repeated loop. No hardware conflict counters or end-to-end speedup were established. Novelty remains inconclusive.

**Audit and publication status.** The v0.10 and v0.15 independent AI audit-result archives were received and integrity-checked; neither reports a mathematical counterexample. The user-supplied v0.16 independent delta-audit report confirms the peak-minimum proof and aggregation, subject to minor editorial qualifications. Its original result archive, independent scripts and logs have now been received and all seven listed SHA256 entries match. The v0.17 editorial revision addressed those qualifications. The v1.0 publication copy preserves the mathematical claims and raw observations; its final editorial and packaging changes have not been independently audited. Publication is authorized by the author; no NVIDIA forum posting has been performed.

# Model

R rows of eight 16-byte blocks, 32 four-byte banks, no padding. Each row is a bijection L_r from logical column x in $\mathbb{F}_2^3$ to physical group g. The block's four words retain their order. A 128-bit phase consists of eight distinct logical blocks, interpreted as one idealized 128-byte phase, not a guarantee of the transaction decomposition of any actual CUDA instruction. An affine phase is a coset of a 3-dimensional subspace of $\mathbb{F}_2^{h+3}$, $R=2^h$. A row-wise XOR layout has $L_r(x)=x\oplus c_r$, with arbitrary c_r (not necessarily linear in r). Global group renaming allows $L_0=\mathrm{id}$ for arbitrary layouts; common XOR permits $c_0=0$ for XOR layouts. The score E is sum over phases and groups of $\max(0,n-1)$, where n is the number of requested blocks in that group. Zero is conflict-free in this model; E is not cycles, wavefronts, or elapsed time. A separate peak score is $\max n$.

# Sharp finite separation (v0.4–v0.6)

Encode block (r,x) by 8r+x. Three affine phases:
```
A = [1,4,11,14,19,22,25,28]
B = [2,7,8,13,17,20,27,30]
C = [3,7,9,13,19,23,25,29]
```

An arbitrary logical-column -> physical-group witness (one row per line):
```
0 1 2 3 4 5 6 7
6 5 2 0 1 4 3 7
6 3 4 2 1 7 5 0
2 6 4 0 7 1 5 3
```
Each phase maps bijectively onto eight groups. Each set is affine (subtract one point by XOR and verify closure). Exhausting 512 normalized row-wise XOR layouts gives no zero and min E=4; deletion of A,B,C gives respectively 8,8,16 feasible shifts.

For R=4, enumerate subspaces by extending each subspace by every vector outside it and deduplicating. Take every coset and deduplicate: 620 phases (also Gaussian binomial [5 choose 3]_2 times 4 = 155*4). Evaluate every phase against every shift (317440 pairs). All individual phases are feasible. All 191890 unordered distinct pairs have 191722 XOR-feasible pairs and 168 XOR-infeasible pairs. Each of those 168 has this row profile: one row has identical half-row membership in both phases; a second row has complementary half-row membership; the other two rows are empty. If the shared half occupies group set S, the other half in each phase must occupy its complement, impossible for disjoint logical halves in a bijection. This is a certificate for arbitrary infeasibility. Thus exactly three distinct full 128-bit affine phases are necessary and sufficient for zero-conflict separation of row-wise XOR layouts from arbitrary row bijections at R=4, G=8, on the fixed logical coordinates. This is a finite computational classification with an elementary obstruction, not a closed-form classification for all row counts or widths.

For R=2 and affine full phases, see verify_v03.py. An affine phase is a hyperplane defined by $\alpha r+\beta\cdot x+\gamma\cdot t=\mathrm{rhs}$ over F2, where t is the aligned vector offset. With inverse row-1 permutation p, row0 identity, collision-free requires $\alpha+\beta\cdot(x\oplus p(x))=1$ for every x. For $\beta=0$ the same formula is valid. Selecting any x and setting $c=x\oplus p(x)$ gives a shift preserving all zero-conflict phases of the original layout. The same c works for a family of such phases. With R=1, all full phases are trivial. Hence the first power-of-two row count admitting this separation is four (for affine full phases, 128-bit case); the minimum number of phases at four rows is three. No claim of minimal byte size over other models or mixed widths.

# Extension and a sufficient condition (v0.5)

For R=8, concatenate the three phases and a copy translated by 32, plus the two copies of the witness. These are affine cosets in F2^6. The components have no shared rows; normalized shifts factor into 512*512*8=2097152 layouts (the free common offset of second component gives factor 8). No feasible shift, min E=8, arbitrary E=0. This is a disconnected embedding, not a connected eight-row obstruction.

Theorem (translation closure). Let the phase family be invariant, including weights if used, under simultaneously translating all logical columns by any XOR d. In the model (even with different aligned vector widths, treating within-block offsets separately), a row-wise XOR layout minimizes total weighted duplicate excess over arbitrary row bijections. Separately, a row-wise XOR layout minimizes maximum local multiplicity over phases/groups/offsets. Weights for sum are nonnegative. Proof: write $p_r(g)=L_r^{-1}(g)$. For any fixed physical group g0 construct $c_r=p_r(g_0)\oplus g_0$. At group g, the inverse shift evaluates logical columns $p_r(g_0)\oplus(g\oplus g_0)$. By translation closure, the vector of local multiplicities over phases is a permutation of that at g0 for the original layout (offset unchanged). Its weighted local sum is constant across all g. Choose g0 minimizing the original local sum; eight times this minimum is at most the original total. For peak score, any g0 gives a peak no greater than original global peak. This proves separate optimality, not simultaneous Pareto dominance for every objective, nor per-phase dominance. Tested 100 arbitrary layouts each at R=4,8 for the 128-bit specialization. The theorem is abstract and applies to arbitrary row counts and power-of-two group counts.

# Exact arbitrary-layout algorithm (v0.7; 128-bit implementation)

For each logical column in each row, form a binary signature of membership in each phase. Columns of the same signature are interchangeable for E. Decompose the row-interaction graph: two rows are adjacent if any phase touches both. Each phase belongs to one component, so E adds across components. For each component, normalize first row to identity by renaming physical groups. Process physical groups j in order. State is remaining multiplicities of each signature in each non-anchor row. Choose one available signature from each such row; add local cost $\sum_i\max(0,n_i-1)$; recurse with decremented counts. Base j=G has zero cost. Every arbitrary layout induces a path and every path reconstructs a bijection; the Bellman minimum is exact. Pruning uses only nonnegative local cost, so no optimum is lost. For component size k, G groups, at most $(G+1)^{G(k-1)}$ count states (loose bound), each at most $G^{k-1}$ choices and O(k*m) cost evaluation for m phases. A sharper uncompressed subset-state bound is $\sum_j\binom{G}{j}^{k-1}$, since all rows consume j columns. Signature compression cannot increase states. This is exponential, not a polynomial-time claim. Implementation contract: the existing exact() implementation accepts equal-size phases; its final NumPy-based check raises ValueError on ragged inputs, as documented by the auditor. No support for unequal-size phases is claimed. Mixed widths: a theoretical generalization concatenates membership bits by (phase, aligned vector offset), and counts duplicates separately per offset; this is not implemented in v0.7.

Independent small brute-force comparisons: 120 random instances, $(R,G)=(2,4)$, $(3,4)$, and $(4,2)$; all agree. Exact DP witnesses for 4 and 8 rows, and an incompatible pair with exact optimum 4. See the retained historical verification logs and current reproduction scripts. No hardware or compiler source comparison in this stage.


## Strengthening of the incompatible-pair certificate
Let $S$ be the four groups occupied by the shared logical half in the common row. In the other row, the two complementary logical halves occupy complementary four-group sets $T$ and $T^c$ under every row bijection. The two duplicate excess scores are $|S\cap T|$ and $|S\cap T^c|$, respectively, because each row itself is injective. Their sum is $|S|=4$ independently of the layout. All other pairs have an XOR layout achieving zero. Consequently no pair separates the two classes even for minimum summed duplicate excess in this fixed four-row 128-bit affine model. This proof and the 168 profiles are checked by verify_delta.py; the minimum-phase claim does not extend to arbitrary widths or arbitrary phase families.

For these 168 pairs, each phase touches exactly two rows, and each row is injective. Hence its peak is 1 when its excess is zero and 2 otherwise. Thus the maximum peak is always 2 and the sum of peaks is at least 3, attained when $T=S$ or $T=S^c$. For the XOR construction, normalize the common row to the identity by a common XOR relabeling of physical groups; this preserves all objectives. Both half-row slices of the first affine phase are cosets of the same two-dimensional column subspace (the kernel of row projection on the phase direction). A relative row XOR translation therefore aligns these slices, giving $T=S$. Consequently XOR and arbitrary row bijections have identical independently minimized sum of peaks (3) and maximum peak (2); for all other distinct pairs both phases can be conflict-free (sum 2, maximum 1). This is specific to the stated four-row full affine-phase model. The author-side verify_v016.py enumerates normalized row-XOR layouts and checks the row-profile hypotheses for all 191,890 pairs; it does not enumerate arbitrary row bijections. The argument above supplies that lower bound. The user-supplied v0.16 independent audit report additionally records a separate exhaustive 8! permutation test for the second occupied row of each of the 168 exceptional pairs, after normalizing the common row by a common group relabeling, with agreement in all 168 cases. The independent script and its retained execution logs have now been received and integrity-checked.

# A quadratic witness and its algebraic degree

Use the three 128-bit affine phases A, B, C defined above. There are four rows, eight aligned 16-byte blocks per row, no padding. The physical group is the block address modulo eight. For a logical block z=8r+x, write r=2r1+r0 and let x1 be bit 1 of x. An explicit row-preserving layout is

$$Q(r,x)=x\oplus\bigl(r_1\land(x_1\oplus r_0)\bigr).$$

Only the lowest column bit changes; the high bits do not change. Hence this is an involution on each row (and on the full address if the row is retained). Its degree over F2 is two: $r_1x_1+r_1r_0$ contributes to bit zero. It is affine in the column for each fixed row, but not globally affine in (r,x). It can be expressed by a conditional one-bit XOR, without a permutation table. This is a mathematical address expression, not a claim about SASS instruction counts or speed.

The resulting row maps are

    0 1 2 3 4 5 6 7
    0 1 2 3 4 5 6 7
    0 1 3 2 4 5 7 6
    1 0 2 3 5 4 6 7

For A, B, C respectively, the ordered group lists are

    1 4 3 6 2 7 0 5
    2 7 0 5 1 4 3 6
    3 7 1 5 2 6 0 4

Each is a permutation of 0..7, so E=0. The normalized arbitrary row-XOR class has 512 layouts; its exact excess-score distribution is 4:46, 6:162, 8:200, 10:64, 12:34, 14:6. Minimum E=4. This is independently verified by scalar set counting in verify_v08.py.

# Global affine maps: crucial restriction

A globally affine bank-group map is $g(r,x)=Mx+Nr+b$, over F2. If the bank-group map is bijective on every row, M is invertible. Relabeling groups by $M^{-1}(g+b)$ preserves all collision counts and reduces g to $x+M^{-1}Nr$, a row-XOR layout. Therefore no such map achieves E=0 on A,B,C. Of 64 normalized maps, 22 achieve the minimum E=4. The quadratic witness reaches zero, so minimum algebraic degree is exactly two among row-bijective bank-group maps that satisfy these phases. The minimal phase-count claim of v0.7 applies to arbitrary row-XOR vs row permutations, not automatically to globally affine maps vs arbitrary maps.

Without the row-bijectivity constraint this separation is false: g(z)=z>>2 already solves A,B,C. This is realized by an invertible permutation of the five block-index bits; it changes the row structure. Enumerating all 155 dimension-two kernels of rank-three linear maps on F2^5 finds eight common complements to the three phase-direction subspaces. All eight intersect the nonzero column subspace. Thus none preserve conflict-free full-row access. Adding a full-row phase as an explicit baseline rules out every globally affine bank-group map even without demanding physical row preservation; Q continues to satisfy it. This is a four-phase construction, not a minimality claim for unrestricted global affine maps.

# Row-wise affine witness complexity

AGL(3,2) has 1344 permutations. With row0 normalized to identity by one global affine group relabeling, exhaustive membership-mask matching over the other three row maps establishes that at least two of those rows must have a nonidentity linear part for this instance. Q attains two. This is relative to the row0 normalization, not a minimum gate count or an unconditional statement under other normalizations. The matching enumeration compresses exactly by three membership masks, retaining the lowest per-row nontranslation cost. Disjoint masks across rows and a union of all eight groups are equivalent to phase conflict freedom.


# Alternative solutions and exact scope
The displayed Q is a witness, not a unique solution, not a new elementary gate, and not an instruction-count optimum. A second family is $L_r(x)=P(x)\oplus c_r$, where P=(0,1,2,3,4,5,7,6) and c=(0,1,4,4). All 5,040 permutations normalized by P(0)=0 and 512 shift tuples normalized by $c_0=0$ were enumerated: 2,580,480 candidates, 1,008 solutions from 840 permutations; no solution with $c_3=c_1\oplus c_2$. The normalization preserves group multiplicities. This witness has no mixed row-column term in its F2 polynomial expression, so such a mixed term is not necessary. Another family consists of row-wise integer modular affine maps $L_r(x)=(a_rx+b_r)\bmod 8$, odd a_r. Normalizing row 0 to identity via a common modular-affine output relabeling leaves 32^3=32,768 layouts; exactly eight satisfy all three phases. One witness is identity for rows 0 and 1, (5,4,3,2,1,0,7,6) for row 2, and (1,0,7,6,5,4,3,2) for row 3. These solutions are not necessarily F2 affine. The degree-two lower bound concerns F2 algebraic degree on fixed bit coordinates, not integer-affine maps, nonlinear coordinate changes, or all compiler transformations.

# Additional DP checks
The unchanged DP was compared against direct occupancy-count enumeration of all 13,824 normalized layouts per instance in 48 additional dense small cases (R=4,G=4, 16 each with 4,5,6 phases). Each has a forced incompatible pair, so every optimum is positive. All objective values and reconstructed layouts agree. These are arbitrary four-element phases in a smaller group model, not a replacement for the requested dense G=8 independent CP-SAT audit, which remains incomplete. The v0.15 independent audit added 70 G=4 cases with 3–7 phases, all agreeing with exhaustive enumeration; it also compared the existing DP to an independent CP-SAT model on 18 G=8, R=4 instances (six each with 4, 5 and 6 phases, arbitrary eight-block subsets, seed 8675309). All 18 CP-SAT results were OPTIMAL and matched the DP, with optima 0–2. This is bounded evidence, not a scalability guarantee or completed large dense G=8 verification; status PARTIAL.

# Exact comparison

On the three phases A/B/C, exhaustive enumeration of the 512 normalized row-XOR layouts yields independently minimized objectives: total duplicate excess E=4, sum of phase peaks=4, maximum phase peak=2. The single shift tuple (0,3,0,3) simultaneously attains all three. The quadratic map attains E=0, sum of peaks=3, maximum peak=1. These minima follow from finite exhaustive enumeration, not measured wavefront counts. The other four test phases are complete rows R0..R3. The unrestricted linear map physical(z)=8*(z mod 4)+floor(z/4) solves A/B/C but has peak 4 on each complete row. The quadratic and row-XOR layouts satisfy all complete rows. All four maps are permutations of the same 32 aligned 16-byte atoms, using 512 bytes without padding.

# Experimental design

In the initial functional and elapsed-timing kernels, each thread block consists of a single warp. All 32 lanes initialize unique physical atoms; a block barrier precedes loads. Only lanes 0..7 perform the 128-bit shared load. The later dependent-load kernel instead initializes physical atoms with self-addressing payloads, as described below. The requested logical addresses in A/B/C are affine parameterizations of exactly the v0.7 phase sets. Each request contains 32 distinct 4-byte words, with no broadcast. In the initial kernels the four 32-bit words are accumulated into four unsigned sums per lane. The host checks the returned values against the expected payload; the dependent kernel uses a separate address and payload validation. The source was intended to repeat shared loads, with addresses computed before the loop. However, the inspected specialized and common elapsed-timing binaries hoist their shared loads outside the repeated arithmetic loop. Those experiments cannot measure repeated shared-load latency or throughput. The later dependent-load test retains the load inside the loop. None of these tests measures the end-to-end address arithmetic cost of the layout. It does not use TMA, ldmatrix, tensor cores, or compiler-specific swizzle APIs. No implication about such instructions or real kernels is made. Actual machine code and active-lane behavior must be inspected. The compiler may lower PTX differently on different architectures.

# CPU tests run

The C++ host checker compiles with `g++ -std=c++17 -O2 -Wall -Wextra -Werror`. It uses the same pure address functions as the CUDA candidate, checks phase sets against the manuscript, all 32 physical positions for bijectivity, and simulates shared stores and loads for 28 combinations / 896 requested words. Python independently enumerates 512 shifts and computes word-bank multiplicities from literal phase sets, then compares all 28 results to the C++ CSV. Both passed. This is not a substitute for nvcc or actual device execution.


# Experimental results and limitations
## Evidence and provenance
User-supplied Windows runs dated 2026-12-03 JST: GTX 1070 (sm_61), driver 582.66, NVRTC 11.8, WDDM. User console reports original GPU data checks 28/28, host rebuild PASS, Windows CPU reproduction PASS. MSVC 2026 incompatible with nvcc 11.8; NVRTC workaround compiled and executed. nvprof 11.8 returned exit 12 in both combined and isolated tests; no hardware bank-conflict counters were acquired. The privately retained original evidence ZIP has SHA256:

```
b6acc2e75efbc36d002e53b04f4615f0a33e10d145c345996206aa92a8c0a6d1
```

All 38 inner hashes verified, all seven device sources regenerated identically from the preserved v0.9 sources and supplied scripts. The three common-kernel binaries are byte-identical across runs, as are the three dependent-kernel binaries. Their corresponding SASS texts are identical across runs. The SASS is supplied evidence, not a new local disassembly. No GPU rerun in this audit preparation environment.

## Initial three-run reanalysis
The independent CSV parser validates unique pair indices, expected condition coverage, positive observations, ratios and balanced within-condition execution orders. 1,376 pair rows total, 2,752 timed invocations represented (128 specialized + 384 common + 864 dependent pairs). These are repeated observations on one GPU, not independent devices. Console reports data validation for each invocation; CSVs retain timings, not per-lane raw checksums. Warmup checks are console-reported only. See recomputed_summary.csv for all 68 condition/run summaries; the original pooled reanalysis log is retained privately.

The specialized-kernel experiment gave phase C 405.648 vs 340.592 microseconds (16/16 wins for quadratic at 8192 iterations), but the same-kernel elapsed-time experiment did not reproduce the advantage: 19/48 wins, pooled paired median XOR minus quadratic -3.920004 microseconds at 8192 iterations. Withdraw the 16% speedup claim. Do not treat the same-kernel null-like result as a formal equivalence test.

The dependent-loop kernel uses one block, 32 threads, eight active load lanes, a fixed binary with runtime packed physical addresses. Each shared atom contains its own shared pointer in word zero. The loaded word zero becomes the address of the next load, repeatedly accessing the same atom. Supplied SASS: initial clock read 0x108, LDS.U.128 R4,[R4] at 0x168, loop backedge at 0x190, final clock read 0x1a8. The eight active lanes execute the same warp instructions; max-lane aggregation is not eight independent measurements. The measured outcome is max across eight active lanes of (end-start)/iterations, including loop, arithmetic and clock overhead. It is not isolated instruction latency, throughput, hardware counter value, or end-to-end application speed. Setup and output store lie outside measured loop.

Pooled across three runs (72 pairs per condition), phase C:
- 1024 iterations: medians 68.036133 vs 66.037598 cycles/iteration, paired median difference 1.998535, 72/72 wins.
- 8192 iterations: medians 68.015625 vs 66.013245, paired median difference 2.002747, 71/72 wins.
- 143/144 total wins across both iteration counts. Approximately 2 cycles or 2.94% reduction relative to the XOR loop, descriptive only.
- A, B and row 0 (phases 0,1,3) have paired median differences near zero at both iteration counts.
- Synthetic control phase 4 (peak 1 vs 2) yields paired median difference -2 cycles at both lengths; phase 5 (peak 4 vs 1) yields +5.999023 and +6.001404 cycles. These agree with the predicted ordering of bank-group multiplicity. No causal attribution exclusively to bank conflict is established by these controls, nor a universal latency formula.

The mathematical contribution remains restricted to the stated logical-coordinate models. The quadratic row-preserving map is not a general replacement for CuTe or Triton, and a non-row-bijective global linear map solves A/B/C alone. No TMA, mixed-width GPU execution, modern GPU performance or hardware metric claim. The finite classifications and proofs have undergone independent AI audit; the remaining implementation, literature and hardware limitations are described below.

## Full specialized-kernel results (both iteration counts)

| Iterations | Phase | XOR median (us) | Q median (us) | Q faster pairs |
|---:|---|---:|---:|---:|
| 1024 | A | 135.120 | 139.104 | 6/16 |
| 1024 | B | 124.416 | 139.408 | 6/16 |
| 1024 | C | 138.352 | 131.504 | 11/16 |
| 1024 | row 0 | 140.544 | 138.176 | 10/16 |
| 8192 | A | 340.080 | 407.296 | 0/16 |
| 8192 | B | 348.416 | 407.344 | 0/16 |
| 8192 | C | 405.648 | 340.592 | 16/16 |
| 8192 | row 0 | 341.152 | 392.448 | 2/16 |

The specialized kernels differ in code generation, and the adverse outcomes in A/B/row 0 preclude a general benefit claim. These results do not identify the specific cause. The v0.15 independent auditor found a post hoc association (J-01) for the eight specialized cells at 8192 iterations: loop-head offset divisible by 128 bytes coincides with the faster cluster in all eight cells. The four aligned heads are XOR A/B/R0 and Q C; the four unaligned heads are XOR C and Q A/B/R0. The common elapsed kernel head is 0x198 (offset 24 modulo 128), with both layouts around 401 us. See `audit_followup.md` for the eight offsets and medians. This is a descriptive association, not evidence of an instruction-fetch mechanism, an independently randomized comparison or a causal test. No post hoc probability is interpreted as confirmatory evidence; the 16% repeated-load speedup remains withdrawn. A controlled real-device code-placement experiment would be needed to test this hypothesis. Same-kernel elapsed timing was noisy relative to a few-percent effect; a lack of a detectable advantage is not evidence of equivalence. The three seed runs were near-consecutive on one device, not independent experimental replications; neither the 143/144 wins nor the 2-cycle difference warrants a device-population inference. The console logs for the initial 28/28 functional checks and warmups are author-reported, not archived raw checksums. The received independent AI audit records seven NVRTC 11.8 Linux recompilations with matching machine-code and other listed non-debug sections; debug-line sections differed. Its SASS hex-word comparisons matched all seven cubins, but mnemonic decoding relied on the supplied disassembly. The audit report and logs were inspected and their archive hashes checked; those recompilations were not repeated in this revision. No direct hardware counter, independent-device GPU rerun, or new elapsed-kernel timing measurement was performed for this revision. The original runs did not archive clock/power telemetry. The subsequent same-device rerun is documented below; it does not retroactively authenticate the original console reports.

## v0.14 same-device follow-up and v0.15 machine-code correction

A user-supplied Windows evidence archive records a follow-up on 2026-12-03, session start 18:30:15 JST, after the early-morning runs around 01:17 JST. Seed 20261203; same GTX 1070, driver 582.66, NVRTC 11.8, Python 3.12.10, NumPy 2.5.2. The archive SHA256 is:

```
dadaf5a17c0df97906b003f8fc19744ffa293ce306c9c1f7f5b0404f74ef7b92
```

The outer manifest covers 48 files and the nested historical v0.9 manifest covers 23 files; all hashes agree. The functional log contains all 28 distinct layout/phase PASS markers; the dependent log records 576/576 measured invocations and 24/24 warmups. These are archived log assertions, not per-lane raw checksum arrays. CPU logs repeat the v0.3/v0.7/v0.8/v0.9 checks; no new Windows execution of the v0.13 delta or dense-DP script is inferred. The pre/post GPU samples show 29 C at 1506 MHz and 30 C at 1683 MHz (P0) around the dependent test. They are snapshots, not continuous clock/power traces or evidence of fixed clocks.

The v0.15 author-side CSV reanalysis added 288 pairs, 12 conditions, 24 pairs per condition, 12 observations in each order. Positive finite measurements, ratio agreement, unique pair indices and complete condition coverage confirmed. All 12 logged summary rows agree within displayed precision. The older three dependent-run CSVs contain 864 pairs. Pooled dependent results now contain 1,152 pairs (2,304 timed invocations); all experiment families together contain 1,664 pairs (3,328 timed invocations). The latter total includes the invalid repeated-load elapsed-timing experiments, retained for transparency rather than pooled as latency evidence.

| Scope | Iterations | XOR median | Q median | Paired median XOR-Q | Q wins |
|---|---:|---:|---:|---:|---:|
| Follow-up | 1024 | 68.036621 | 66.036621 | 1.999023 | 24/24 |
| Follow-up | 8192 | 68.014404 | 66.013794 | 2.001892 | 24/24 |
| Four runs pooled | 1024 | 68.036133 | 66.037109 | 1.999023 | 96/96 |
| Four runs pooled | 8192 | 68.015503 | 66.013306 | 2.002441 | 95/96 |

All values are cycles per dependent-loop iteration; paired medians need not equal differences of marginal medians. The pooled distinguishing phase has 191/192 Q wins across both iteration counts (96/96 at 1024 and 95/96 at 8192); reduction of the 8192-iteration marginal medians is approximately 2.94%. The six phases, including synthetic controls, and both iteration counts are reported in `rerun_summary.csv` (12 new and 12 pooled summaries); both execution-order strata are included. Repeated pairs and seeds are not independent GPUs or a device-population sample. The follow-up improves temporal reproducibility on this one device, not architectural generality.

Independent v0.15 reaggregation agreed on all 24 summary rows. All observations are retained. The only distinguishing-phase loss is DEPENDENT_04, 8192 iterations, phase C, pair 1, order 1-2: XOR 68.022949 and Q 113.240234 cycles/iteration. Using the retrospective flag max(XOR,Q)>80 cycles/iteration, 10 of 1152 pairs (0.87%) are flagged, all at 8192 iterations (10/576; 7 on XOR and 3 on Q). Three flagged pairs are phase C; seven are other phases. The 8192/C paired mean is 2.0187, the median 2.0024 and the leave-one-pair-out median range 2.0023–2.0026. The median and win/loss counts are the principal descriptive summaries, without exclusion. A sensitivity check excluding only the three flagged 8192/C pairs gives a paired median of 2.0023 over 93 pairs; the primary analysis still uses all 96 pairs. No cause of the excursions has been identified: per-invocation SM clock/power, scheduling and interference were not logged. The follow-up has only pre/post telemetry snapshots. No independence-based p-value or confidence interval is used to infer a device population or independent-run replication.

**Machine-code correction:** the fresh Windows cuobjdump text contains 28 specialized functions and one dependent function. Their printed 64-bit instruction/control words reproduce the corresponding ELF `.text.*` sections byte for byte. The new dependent `.text.phase_common` equals all three archived earlier dependent kernels; normalized device sources also agree. In this function, the load at 0x168 is inside the backedge 0x190 -> 0x158, with clock reads at 0x108 and 0x1a8. `LDS.U.128 R4,[R4]` feeds the next address; the initial shared word stores its own address. By contrast, all 28 specialized functions in the archived initial elapsed-timing binary and the fresh functional binary, and all three earlier common elapsed-timing binaries, have no LDS instruction inside their repeated-loop backedge intervals. They execute a load before the accumulation loop, not one load per repetition. This is a concrete compiler-hoisting limitation, not merely a hypothetical confound. The withdrawn 16% result must not be described as a repeated-load speedup, and the common elapsed-timing null result cannot adjudicate repeated-load latency either. Functional correctness checks remain valid for their executed instructions. Only the dependent-loop experiment supports the limited latency-proxy claim. The byte comparison uses supplied cuobjdump disassembly and a local ELF parser; it does not independently decode proprietary instruction encodings or run a GPU here.

No hardware conflict counters, causal exclusivity, end-to-end speedup, human peer review, modern GPU measurements, or independent-device replication are established. Original raw binaries/disassembly/logs and complete historical archives are PRIVATE. Candidate CSV/source copies and telemetry are included without local path logs. The received v0.15 independent audit confirmed the supplied SASS-word/ELF match across nine sets and the loop placement analysis; the auditor corrected the earlier I-02 interpretation (common elapsed timing is invalid for repeated-load measurement, not merely underpowered). Independent mnemonic decoding and GPU execution remain NOT TESTED. The audit also reports two new NVRTC 11.8 Linux rebuilds matching non-debug sections, with debug-line and associated relocation differences; raw binaries are not byte-identical. See audit_followup.md for unresolved conditions and the distinction between received audit evidence and current author-side verification. Novelty INCONCLUSIVE; REFERENCES PARTIAL; v1.0 preprint.

# Related work and novelty status
See LITERATURE_STATUS.md for the claim-by-claim comparison and access limitations. The main contribution candidates are the restricted minimal three-phase separation, its finite pair classification and the minimum F2 algebraic degree under row-bijectivity. The two-row theorem, translation-closure theorem, and exact DP are supporting results rather than priority claims. Earlier memory-skewing literature already addresses XOR mappings, linear versus nonlinear layouts, multiple patterns and optimization. No claim of first-ever nonlinear swizzle, new bank-conflict law, patent novelty, or superiority to Triton/CuTe is made.

# Selected related-work records

The following records are pointers, not a claim of complete full-text review. The full access and comparison ledger is supplied as `LITERATURE_STATUS.md` in the reproduction candidate.

- Shapiro, *Theoretical Limitations on the Efficient Use of Parallel Memories* (1978), <https://doi.org/10.1109/TC.1978.1675122>. Journal full text not checked.
- Frailong, Jalby and Lenfant, *XOR-Schemes: A Flexible Data Organization in Parallel Memories* (ICPP 1985), pp. 276–283. Bibliography: <https://dblp.org/rec/conf/icpp/FrailongJL85>. Full text not obtained.
- Colbourn and Heinrich, *Conflict-Free Access to Parallel Memories* (1992), <https://doi.org/10.1016/0743-7315(92)90116-5>. Abstract-level comparison only.
- Lee, US5394553A (1995), <https://patents.google.com/patent/US5394553A/en>. Prior author-side HTML comparison; independent auditor used a secondary summary.
- *Linear Layouts*, <https://arxiv.org/abs/2505.23819>, and *HipKittens*, <https://arxiv.org/abs/2511.08083>. Historical comparisons and access limits are recorded in the ledger. Fixed-commit CuTe/Triton comparison remains incomplete.

# Reproduction
Run `python verify_v03.py`, `python verify_v07.py`, `python verify_v08.py`, `python verify_v09.py`, `python verify_delta.py`, `python verify_dense_dp.py`, and `python verify_v016.py` from this directory (NumPy required). The historical C++ and CUDA sources are preserved. The timing scripts require the appropriate CUDA driver/NVRTC environment; see README.md in the separate reproduction candidate for the recorded configuration and commands. Record any new logs separately. Use the dependent-load script for repeated-load latency proxy measurements; the other elapsed-timing scripts are retained only as historical negative/control experiments with compiler hoisting. The private delta verifier can reproduce archive/CSV/SASS-byte checks on CPU. `experiment_data` contains raw CSV and generated source copies; original binary/SASS evidence is withheld in the private archive due to debug-path privacy. Archived device_source.cu files may use Windows CRLF while the compiled source string used LF; historical source verification normalizes newlines. This is not raw-byte identity between saved source and compiled string. The current manifest hashes the archived bytes. Publication of this preprint was authorized by the author. NVIDIA forum posting is not authorized. All rights reserved. The author attribution is Ryutaro Yonezu; private evidence is not included.

# No.95 Lean formalization scope

Lean 4.36.0 source is kept in this draft branch separately from the published
v1.0 manuscript and release. `lake build No95PairChunk0` through
`No95PairChunk7`, `lake build No95Obstruction`, the profile and final bridge files, and the four-row score bridge are
checked in GitHub Actions on pull requests.
No `sorry`, `admit`, `native_decide`, or unproved custom axiom is used.

## Checked finite model

- `No95Lean.lean` checks the three displayed phases, the row-bijective
  quadratic witness with zero excess, and the exact row-XOR lower bound four
  over all 4,096 shift tuples, with an attaining tuple.
- `No95Census.lean` checks that the generator has 155 distinct three-spaces
  and 620 distinct translated phase masks.
- `No95GeneratorComplete.lean` defines a rank-three affine phase as a
  translation of the eight XOR sums of any independent triple in F₂⁵. Its
  theorem `all_rank_three_affine_phases_generated` proves every such phase
  belongs to the 620-element list, for any ordering of the chosen basis.
  The proof verifies basis-swap invariance and then sorts the three basis
  elements, connecting the generator's ordered triples to the full class.
- `No95PairCertificate.lean` checks coverage and distinctness of the 620
  generated phase masks, and that exactly 168 of the 191,890 unordered pairs
  have disjoint certified XOR-feasible shift sets. All such pairs have the
  specified two-row half-membership profile.
- Every one of the 620 feasible-shift masks is recomputed from the model in
  the certificate file and eight contiguous chunk files. The first 32 are
  checked in the certificate file and rows 32–619 in chunks of at most 74.
- `No95Obstruction.lean` proves for an arbitrary four-element shared group
  list and any Boolean partition of the other row's groups that the two
  overlap counts sum to four, so both cannot vanish. It also checks
  all 70×70 four-group mask pairs using the paper's exact duplicate-excess
  definition and proves the resulting equality for arbitrary four-group masks
  in 0..255. It verifies the concrete quadratic formula and a parallelogram witness showing that this
  map is not globally affine over F₂.

- `No95ProfileBridge.lean` verifies that each of the 168 certified exceptional
  pairs has an explicit common logical four-column row and an explicit row
  with complementary four-column slices, with the other rows empty. For
  every such pair and arbitrary physical four-group masks S and T, the
  formal mask score equals four.

- `No95Representation.lean` and `No95FinalBridge.lean` connect the certified
  witnesses to the paper's two-row duplicate score. In
  `every_exception_inverse_row_score`, each of the 168 certified exceptional
  pairs has two-row score sum four for any bounded inverse-row map whose common-row
  values permute the eight columns.
- `No95FullScore.lean` defines the original four-row local multiplicity score
  as the sum over eight groups of max(0, occupied row count − 1). It proves
  that this equals the two-row score when the other two rows are empty.
  `No95Complete.lean` verifies the empty-row certificates for every one of
  the 168 exceptional pairs, then proves the full four-row scores sum to four
  for arbitrary row-bijective layouts (expressed by inverse row permutations).

## Degree, score equivalence, translation closure and signature DP

- `No95AffineDegree.lean` constructs a single injective group relabeling and a four-offset XOR tuple for any row-bijective map of the form Mx + Nr + b. The equality of list scores holds for every phase on the 32 blocks.
- `No95PolynomialDegree.lean` evaluates lists of binary monomials on the five input bits. `minimum_zero_excess_degree_two` gives the lower bound four on A,B,C for every row-bijective degree-at-most-one polynomial and supplies a row-bijective degree-at-most-two witness attaining zero.
- `No95ScoreIdentity.lean` proves the counting identity for eight requests, constructs a bounded inverse on the physical groups, and equates the original forward list score and four-row inverse multiplicity score for every mask with eight selected blocks.
- `No95Translation.lean` derives row-XOR dominance from invariance of the weighted phase list up to permutation for every common XOR translation. It treats offsets separately and proves weighted-total and peak bounds for their respective choices of shift. The ordered weighted theorem accepts, for example, real-valued charges through explicit order and addition laws.
- `No95DynamicProgram.lean` proves attainment and optimality of the signature-stock Bellman recurrence for an anchored component, with a physical-column permutation realizing each feasible signature order. The duplicate cost counts the anchor and the remaining rows in each phase.

## Remaining scope

The generator covers all rank-three cosets given by independent triples. Characterizing every eight-element ternary-closed subset starting only from its closure predicate is a separate theorem. The DP proof covers the mathematical recurrence. The Python implementation, its pruning and runtime bounds, and the empirical GPU measurements have separate verification evidence. These theorems do not certify every ancillary finite count in the manuscript.

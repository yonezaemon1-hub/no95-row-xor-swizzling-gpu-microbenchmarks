# No.95 Lean formalization scope

Lean 4.36.0 source is kept in this draft branch separately from the published
v1.0 manuscript and release. `lake build No95PairChunk0` through
`No95PairChunk7` and `lake build No95Obstruction` are checked in GitHub Actions.
No `sorry`, `admit`, `native_decide`, or unproved custom axiom is used.

## Checked finite model

- `No95Lean.lean` checks the three displayed phases, the row-bijective
  quadratic witness with zero excess, and the exact row-XOR lower bound four
  over all 4,096 shift tuples, with an attaining tuple.
- `No95Census.lean` checks that the generator has 155 distinct three-spaces
  and 620 distinct translated phase masks.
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

## Remaining proof boundaries

The generic four-group-mask collision theorem now uses the paper's
duplicate-excess score. The reduction from `exceptionalProfile` and an
arbitrary row-bijective layout to its shared and complementary physical
four-group masks is still explained mathematically, rather than proved as
a Lean theorem. The finite generator is not accompanied by a generic
proof that every eight-element ternary-closed subset of F₂⁵ is one of its
cosets. The universal degree-one lower bound requires a formal reduction of
every row-bijective globally affine group map to a row-XOR map; the
parallelogram witness alone concerns the displayed quadratic map. The
translation-closure theorem, exact arbitrary-layout dynamic program, and
hardware measurements are outside this Lean proof. Thus this is a verified
finite-model supplement, not a formalization of the entire paper.

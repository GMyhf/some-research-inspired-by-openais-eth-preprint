# Radius, visited space, and the source-length scaling

## Actual local resource semantics

Frozen CP74 NativeDfsFileCallSpace.lean defines FileCall.Returns from
one concrete run at t: stopped, output head at origin, equality to the
whole canonical output file on both tracks at every integer position,
and all-prefix Contained. This last predicate, from
QuadraticVerifierPhysicalReplaySpace.lean, universally quantifies
u <= t and every tape i and traps the actual integer head in [-W,W].
It is not a stored-output count or a final-state-only statistic.

VisitedPrefix.lean counts the image of the finite set of clock indices
0,...,t under each head function. The sum of these image cardinalities
is at most tape_count*(2W+1). Companion read/write tracks do not enlarge
the position range; charging physical bits instead of tape columns
costs a fixed factor of two for this machine model. Counting initialized
but never visited input cells adds at most the initial file length L in
columns (2L in track bits), as the input-file representation has no
nonempty positions outside [0,L-1]. This does not require L <= W.

Verified portable replay at prefix-portable-fresh-02 has only propext,
Classical.choice and Quot.sound for both named theorems. Source SHA:
67a2c33914bf0613674776710d29d473e1ec5527797f992272ba412157948e95.

## Source size

CanonicalLength.source_length_bounds directly proves the two CP74
inequalities n+2+4m <= L <= n+2+4m+km(8n+4) for legal codes of width <= k.
Here m is the length of the physically canonical clause list. In the
typed Formula interface, formula_rows_count binds that length to F.card.
For that domain, FixedCanonicalRate.canonical_length_poly bounds
L+n+m+1 by (8+12k)(n+m+1)^2; FixedUniformRate uses it to absorb the earlier
polynomial into the target scale. One does not need an L-to-n separate
reverse estimate for the polynomial in n+m, although the already-proved
lower inequality yields n+m+1 <= L. For raw input with duplicated rows,
these substitutions must use actual list length, not F.card alone.

These formulas apply to the project-local canonical encoding. They do
not substitute for official Encoding.formulaBitLength lemmas, transport
of every physical microstep, visited-tape initialization conventions, or
a same-trace bound in official PrimitiveMachine.

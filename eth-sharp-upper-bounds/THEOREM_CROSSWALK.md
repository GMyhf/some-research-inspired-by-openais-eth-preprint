# Canonical endpoint crosswalk

The outer Lean predicate `SharpETH.Ordinary.SharpCountsBoth k Z` says both
bounds hold for the **same** ordinary file-tape `Routine` Z. The target
theorem fixes k≥2 and chooses Z before receiving a formula, a density
constant, or a branch. Its input is the literal canonical bounded-width
CNF byte encoding; its output is the binary encoding of the **exact**
source count. The conditions `physicallyCanonical i.rows` and `widthOK k i`
are retained: this theorem is not yet an adapter for arbitrary external
DIMACS/text encodings. Input/output model compatibility with the official
comparator is a separate check.

## Quantifiers and scales

- Arbitrary density: fixed A,p,B,q,R,E for the chosen k/program:
  t≤A(n+m+1)^p·2^(E+R·max(0,generalScale(n))) and the same run uses
  visited-tape space ≤B(n+m+1)^q.
- generalScale(n) is n·log₂(log₂ n)/√(log₂ n). The extra finite exponent
  offset and clipping cover small lengths without changing the asymptotic
  rate.
- Fixed density: for every fixed natural δ, constants may depend on δ but
  Z does not. On m≤δn its time is bounded by a polynomial of n+m+1
  times 2^(C(k,δ)·n/√log₂(n+16)); it still has polynomial visited space.
- The predicates record an actual `Z.takes` witness in each case, carrying
  the same exact input and output and the stated time/space, not just a
  bound on some representation.

## Local validation that cannot be promoted to final release by itself

Native branch endpoints use Lean 4.24 and a pinned Paper VII proof basis.
The exact retained-mode callback, exact accumulator, and all reached
residual branches under the verified raw syntax are strict. The all-width
bounded fallback uses a fixed eventual cutoff before reading any input.
The exact final theorem is `SharpETH.Ordinary.t2_fully_native_both`. Its targeted fresh replay is documented in AUDIT. Do not claim a formal official Lean 4.34.1 build or an
upstream comparator acceptance based on this local result.

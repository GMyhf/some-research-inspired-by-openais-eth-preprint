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

## OpenAI comparator (Lean 4.34.1) vs. the standalone routine (Lean 4.24.0)

The upstream target is selected by the [comparator configuration][o-config]:
challenge module `ComparatorChallenges.SubexponentialSAT`, solution module
`OAI.Algorithms.SubexponentialSAT.Main`, and comparison theorem
`OAI.Algorithms.SubexponentialSAT.SqrtLogSpace.exact_count_and_sat`.
`Comparator` here refers to that configuration, not to a machine type.
The links pin the upstream repository revision; the standalone links refer
to this release's source tree.

| Field | OpenAI comparator contract | Standalone contract | Relationship |
| --- | --- | --- | --- |
| Formula and width | `F : SAT.CNF (Fin n)`, a finite set of finite sets of literals; `SAT.WidthAtMost k F`. The literal has fields `variable : Fin n` and `positive : Bool`. [Definitions][o-sat] | [`CanonicalDispatch.Input`][s-input] has `n : ℕ`, `rows : Rows` (a `List (List Nat)`), `F : Formula (Fin n)` (a `Finset (Finset (Fin n × Bool))`), and `exactRows : entireCodeRelation n rows F`. [`widthOK k i`][s-width] is `∀ row ∈ i.rows, row.length ≤ k`. The semantic witness `F` is not on the input tape. | The literal record corresponds to the pair `Fin n × Bool` by projection and reconstruction. The input bridge provides an actual `Equiv` of the two finite-set formula types, and proves satisfaction/count preservation and equivalence of the two width tests. |
| Literal and word encoding | [`Encoding.encodeCNF {n : ℕ} (F : SAT.CNF (Fin n)) : List Bool`][o-encode] returns `encodeNat n ++ encodeList (encodeList encodeNat) (cnfNumbers F)`; `encodeNat n := List.replicate n true ++ [false]`. A frame is a fold with seed `[false]` and step `fun b rest => true :: b :: rest`. Literal code is twice the variable index plus the polarity bit. `cnfNumbers` sorts the rows lexicographically; each row is sorted by code. | [`src i`][s-input] is [`source i.n i.rows`][s-ragged]: `unary n ++ encodeList (encodeList unary) rows`, with `unary n := tally n ++ [false]` and recursive framing `[] ↦ [false]`, `b :: xs ↦ true :: b :: frame xs`. [`encodePair`][s-relation] uses `2 * lit.1.val + lit.2.toNat`. | Same unary and nested framing conventions, not DIMACS or binary-index input. The input bridge proves exact word equality for **the upstream encoder's ordered rows**. This does not identify the encodings of arbitrary permutations of those rows. |
| Canonicality | The input is `Encoding.encodeCNF F`: Finsets remove repetitions before encoding, and the encoder orders both levels. [Definitions][o-encode] | [`physicallyCanonical (rows : Rows) : Prop`][s-canon] is `rows.Nodup ∧ ∀ r ∈ rows, r = r.toFinset.sort (· ≤ ·)`. [`entireCodeRelation`][s-relation] covers rows and clauses in both directions, with a code-membership equivalence for each represented clause. | An explicit premise on standalone **raw rows**, not an extra mathematical restriction on upstream Finset formulas. The standalone predicate does **not** require lexicographic order of clauses. In addition to the standalone `formulaCodes_physicallyCanonical` lemma, the input bridge proves `canonical` for **every upstream encoded Finset formula**. No such guarantee is asserted for arbitrary raw input. |
| Program and transition | [`PrimitiveMachine`][o-machine] has `tapeCount stateCount : ℕ`, `inputTape : Fin tapeCount`, `start : Fin stateCount`, `scan : Fin stateCount → Fin tapeCount` and a transition of type `Fin stateCount → Option Bool → Bool ⊕ (Fin stateCount × Turing.TM0.Stmt (Option Bool))`. One primitive step uses the selected tape for the read and at most one move or write, or enters a Boolean terminal state. | [`Routine`][s-routine] has `device : Decider` and `out : Fin device.k`. `Routine.takes (r : Routine) (x y : Word) (t W : ℕ) : Prop` is `FileCall.Returns r.device r.out (Fields.word x) (Fields.word y) t W`. The device uses simultaneous two-bit track updates. | Different transition granularities and halt interfaces. The checked transport serializes the source transitions on a finite primitive controller. It is a charged simulation in one direction, not an isomorphism. |
| Halting and exact output | The comparator requires an exact count tape `Turing.Tape.mk₁ ((countWord (SAT.count F)).map some)`, an exact one-bit answer tape, and terminal state `Sum.inl (decide (0 < SAT.count F))`. It also requires decoding equality and count-word length at most `n + 1`. [Statement][o-contract] | [`FileCall.Returns (D : Decider) (o : Fin D.k) (x y : Input) (t w : ℕ) : Prop`][s-returns] lets `S := run D.machine (D.initial x) t` and requires `D.stopped S ∧ S.head o = 0 ∧ (∀ z b, S.tape o z b = RawWriter.sourceCell y z b) ∧ Contained D.machine (D.initial x) t w`. [`out i`][s-input] is `countWord (sourceCount i.F)`. | The [count-word convention][s-word] is the same little-endian Boolean word at equal numerical count: `[false]` for zero, `Nat.bits` otherwise. That is a word-level equality, not physical tape equality. The standalone contract designates one output file. The checked renderer maps both source output tracks to the exact official count/answer tapes and Boolean halt on the simulated run. |
| Time | [`Trace (step : α → Option α) : ℕ → α → α → Prop`][o-machine] counts successful steps, by zero-step reflexivity and one-step cons. The comparator measures `Trace (locatedStep machine) time (locatedInit machine (Encoding.encodeCNF F)) final`. [Statement][o-contract] | `t` is the iteration count in `run D.machine (D.initial x) t` above, not a count of primitive official actions. The time inequality and `Z.takes` in [`SharpCountsBoth`][s-both] use the same `t`. | These are physical costs in their respective models. For a source routine with `h` tapes, the transported run costs at most `(6*h+2)*t + 5*x.length + 5*y.length + 2*h + 8`, including input setup, final writes and halt. The comparator's existing public rate is its own squared-log-log scale. |
| Space | [`visitedSpace {machine : PrimitiveMachine} (c : LocatedCfg machine) : ℕ`][o-space] is `∑ i, (c.upper i - c.lower i + 1).toNat`. `locatedInit` sets all heads and lowers to zero; the input upper starts at `Int.ofNat (input.length - 1)`, all other uppers at zero. The bound is required at every trace prefix. [Statement][o-contract] | [`Contained M C t b : Prop`][s-span] is `∀ u ≤ t, ∀ i : Fin k, -(b : ℤ) ≤ (run M C u).head i ∧ (run M C u).head i ≤ (b : ℤ)`. `SharpCountsBoth` supplies a polynomial radius for that same run. | The radius condition bounds head positions, not the official sum and not the preloaded input extent. The checked transport accounts for that extent, setup, output conversion and every intermediate primitive position; its visited-space bound is polynomial without charging trace duration as space. |
| Size parameter | `formulaBitLength F := (Encoding.encodeCNF F).length`; the resource polynomial is in `formulaBitLength F + 1`. [Statement][o-contract] | [`size i := i.n + i.rows.length + 1`][s-width]. `src_length_sq` proves `(src i).length + 1 ≤ (8 + 12*k) * (size i)^2` under `widthOK k i`. | Polynomial-size comparison is separate from execution simulation. The declared variable count includes unused variables on both sides. No identity of the two size parameters is needed or asserted. |

### Checked transport

In the [crosswalk replay][s-crosswalk], the theorem
`SharpETH.Crosswalk.Input.sharp_on_comparator_words` first specializes the
actual standalone routine to the exact comparator input word and count, with
its polynomials expressed in comparator input bit length. Then
`SharpETH.Crosswalk.Full.primitive_file` constructs one primitive trace
through input setup, native step simulation and output rendering, with the
space cost taken from every prefix of that same trace.

The final theorem `SharpETH.Crosswalk.Full.sharp_on_primitive` chooses a
single finite primitive machine and its two output ports before either density
regime, retains both sharp exponential terms, and proves exact physical tapes,
Boolean halt, numerical decoding and output length. The fixed-width and
fixed-density premises are the mathematical premises displayed in that
theorem. There is no extra raw-canonicality hypothesis on comparator inputs.

The full composed proof is checked on Lean 4.24.0 against the pinned upstream
compatibility interface. Seven [field-level checks in Lean 4.34.1][o-replay]
are verified separately against the pinned upstream definitions. The
composed theorem is not an upstream Lean 4.34.1 build or a result accepted by
the OpenAI comparator. No upstream changes are required to replay this bundle.

[o-config]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.json
[o-sat]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.lean#L10-L50
[o-encode]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.lean#L52-L81
[o-machine]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.lean#L83-L130
[o-space]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.lean#L149-L189
[o-contract]: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SubexponentialSAT.lean#L194-L219
[s-input]: rebuild/src/SharpFixedCanonicalDispatch.lean#L15-L23
[s-width]: rebuild/src/SharpFixedUniformDispatch.lean#L11-L38
[s-ragged]: rebuild/src/CanonicalRagged.lean#L4-L18
[s-relation]: rebuild/src/SharpFixedCodeRoundtrip.lean#L6-L32
[s-canon]: rebuild/src/SharpFixedOrderedCanonical.lean
[s-routine]: rebuild/src/Paper7/NativeDfsFiniteDispatch.lean#L11-L16
[s-returns]: rebuild/src/Paper7/NativeDfsFileCallSpace.lean#L11-L13
[s-word]: rebuild/src/CanonicalCountWord.lean#L19
[s-span]: rebuild/src/Paper7/QuadraticVerifierPhysicalReplaySpace.lean#L6-L7
[s-both]: rebuild/src/T2OuterDispatchAdaptiveShared.lean#L737-L747
[s-crosswalk]: AUDIT/comparator-crosswalk/README.md
[o-replay]: AUDIT/comparator-crosswalk/official-4341/REPLAY.md

# Ten Left to Solve statements checked in Lean

On December 12, 2026 the ten individual records below had an open research label and a null solution field in the Left to Solve API. Each link in the left column leads to the catalogue entry. Each file proves its posted Lean declaration with its original definitions. Several authors asked a broader question on MathOverflow. The ten proofs establish the statements in the middle column. They carry no claim of priority or public acceptance.

| Entry | What Lean proves | Proof |
|---|---|---|
| [103196](https://lefttosolve.com/p/mo-103196) | For all N ≥ 6, multiplying the specified pair of binary polynomials by X + 1 strictly decreases total support size. Internal terms cancel in characteristic two. | [Lean](MO103196.lean) |
| [126549](https://lefttosolve.com/p/mo-126549) | The interval probability for Y is bounded by the integral for X on the enlarged interval. The event inclusion holds almost surely. | [Lean](MO126549.lean) |
| [134290](https://lefttosolve.com/p/mo-134290) | The cubic for Hofstadter’s Q satisfies the value and derivative conditions at the join and is positive through x = 3. Later recursive values are outside this theorem. | [Lean](MO134290.lean) |
| [138287](https://lefttosolve.com/p/mo-138287) | For a walk of length three on two adjacent vertices the weight is at most max(2a+b,a+2b). | [Lean](MO138287.lean) |
| [141970](https://lefttosolve.com/p/mo-141970) | Symmetric Z-matrices with unit column sums are invertible with entrywise nonnegative inverse. A minimum coordinate proves the comparison principle. | [Lean](MO141970.lean) |
| [162476](https://lefttosolve.com/p/mo-162476) | The supplied order-two cube has twelve distinct line sums, exactly 0 through 11. [The larger construction](Cube.md) has a separate proof. | [Lean](MO162476.lean) |
| [172405](https://lefttosolve.com/p/mo-172405) | Every group subset satisfies A ⊆ AA⁻¹A, witnessed by x = xx⁻¹x. This gives a containment in the concrete model. | [Lean](MO172405.lean) |
| [184230](https://lefttosolve.com/p/mo-184230) | Every indicated compactification of a connected locally finite graph’s geometric realization is connected. A continuous Boolean map is constant along edges, then walks, then the whole realization. Take the closure of the image. | [Lean](MO184230.lean) |
| [186227](https://lefttosolve.com/p/mo-186227) | For every positive even length and exactly half ones, only the two alternating patterns minimize the specified discrepancy. Each interval attains the smallest error allowed by parity. Equality on length-two intervals forces alternation. | [Lean](MO186227.lean) |
| [187699](https://lefttosolve.com/p/mo-187699) | For a prime the only divisor partitions are all ones and the singleton prime. | [Lean](MO187699.lean) |

## How to verify

Run from the maths repository with Elan on PATH and the existing TierA/LeafBridge Mathlib dependencies installed.

```sh
python3 -B LeftToSolveTen/verify.py
python3 -B LeftToSolveTen/cube.py
```

The [verifier](verify.py) compares each definition block and theorem signature with a normalized digest from the downloaded statement. It strips comments, differences in whitespace and local private proof helpers for that comparison. Use `--upstream` to also download the raw sources and check their exact SHA-256 digests. Changes on the upstream main branch will trigger a mismatch. The source comparison is specific to these ten single-target files.

The verifier compiles the files as sections of one module. It treats warnings as errors except for the class-definition reducibility warning in the upstream topology definition. It checks the printed dependencies of all ten conclusions and the separate lifting lemma against propext, Classical.choice and Quot.sound. Then Lean’s stock leanchecker replays the module relative to its Mathlib imports. The [receipt](receipt.json) records the toolchain, replay and proof file digests. The [source manifest](sources.json) gives author credits, links to the MathOverflow posts and formalization notes from the downloaded declarations. No proof was submitted.

This separation of exact scope, written arguments and verification records is informed by [Cinna Davis’s collection](https://itsdavis.com/solved-conjectures/) and its [verification guide](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification.md).

## Beyond the formal statements

The following are written arguments for broader versions. They are separate from the checked declarations.

**[126549](https://mathoverflow.net/questions/126549) — Sharpness.** Put b = a(1+ε). For any absolutely continuous nonnegative X, map the interval [a/β,b] affinely onto [a,b], leaving X unchanged outside that interval. The affine map lies between x and βx by checking both endpoints, and its slope is positive. Thus Y still has a density and the probability of landing in [a,b] equals the full upper bound. As ε decreases this construction varies Y. There is no uniform bound tending to zero from the law of X and the sandwich alone when X has positive mass in (a/β,a). For a fixed absolutely continuous Y the interval probability does tend to zero.

**[138287](https://mathoverflow.net/questions/138287) — Arbitrary graph and length.** Keep the set S of vertices used since their last neighbor appeared. Initially S is empty. Vertex v is legal exactly when v is outside S. After appending v the next state is (S minus the neighbors of v) union {v}. These states are independent sets. Store the largest total weight for each reachable state after each step, taking a maximum when two histories converge. The update captures every legal extension and retains the best history because future legality depends only on S. The maximum after k steps divided by k is the exact optimum if a legal sequence exists.

**[103196](https://mathoverflow.net/questions/103196) — A decision algorithm over the binary field.** For any given finite family of binary polynomials with maximum degree d, store the last d coefficients of a multiplier, reading low degrees first. A new input bit determines one coefficient of each product by convolution. Charge the number of output ones. Start with d zeros and force the first input bit to one, since shifting a multiplier preserves all weights. Find the cheapest continuation back to the zero state with nonnegative edge costs, allowing the empty continuation. Padding a polynomial by d zeros gives such a path. Conversely a path ending in the zero state has no further nonzero output on zero input. The resulting minimum equals the least total product weight. Compare with the weight for multiplier one. An all-zero family satisfies the property trivially.

**[187699](https://mathoverflow.net/questions/187699) — General enumeration.** For any positive n take the coefficient of xⁿ in the product of 1/(1−xᵈ) over positive divisors d of n. Each multiplicity choice contributes once. Equivalently start with a table indexed from 0 to n, with only entry zero set to one. For each divisor d and increasing indices j from d through n add entry j−d to entry j. This counts all multiplicities of d without distinguishing permutations. Return entry n.

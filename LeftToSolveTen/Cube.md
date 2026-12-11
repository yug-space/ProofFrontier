# Cubes with consecutive line sums

For every integer n ≥ 2 there is an integer cube of side n whose 3n² axis-parallel lines have sums 0 through 3n²−1 exactly once each. The construction below allows negative entries. Adding a common constant to every cell makes all entries nonnegative if desired, shifting every line sum equally.

**Prior work and scope.** [Peter Dukes’s question](https://mathoverflow.net/questions/162476) asks for integers. [Dukes and Niezen (2021)](https://arxiv.org/abs/2106.12306) address the stronger problem with nonnegative entries and prescribed starting value. The construction here makes no priority claim. The use of a semimagic square and a balanced array of digits is related to [Froncek’s magic rectangle sets, Theorem 3.1](https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p345.pdf). Lean checks the [order-two example](MO162476.lean) and the [general lifting identity](CubeLift.lean). The construction of the three input squares is proved below in prose. The [Python implementation](cube.py) checks every line for orders 2 through 50.

## Three squares of prescribed line sums

Use indices 0 through n−1. For n = 2 take the example in the question. For n ≥ 3 take a square H containing 0 through n²−1 once each, with a common sum in each row and column. Explicit formulas appear below.

Make n rows of three digits, each a permutation of 0,1,2. For even n take pairs of reverse rows. For odd n start with three cyclic rotations and pair the remainder in reverse rows. Each column sums to n. Call the resulting array D. Define three squares

```text
F_q(i,j) = H(i,j) + n² D((i+j) mod n, q),   q = 0,1,2.
```

Each cell of H receives each of the three multiples 0, n², 2n² once across the squares. Thus all desired integers occur exactly once. In each row or column the index (i+j) mod n runs over all residues. Hence every row and column of every square has sum R = n(n²−1)/2 + n³.

## The lift

Write A, B, C for these squares, and let e(i) be one if i is zero and zero otherwise. Set

```text
T(i,j,k) = e(i) A(j,k) + e(j) B(i,k) + e(k) C(i,j)
         − R [e(i)e(j) + e(i)e(k) + e(j)e(k)]
         + nR e(i)e(j)e(k).
```

Summing over i gives A(j,k). The other two face contributions R e(j) and R e(k) cancel with the first two corrections. The third correction contributes −nR e(j)e(k), canceled by the last term. The other axes give B and C by the same calculation. This is the identity proved in Lean.

## Building H

- For odd n, take n times the residue of i+j plus the residue of i+2j, both modulo n. The two residues determine i and j uniquely. Each residue runs through all values in each line because 2 is invertible modulo n.
- For n divisible by four, start with ni+j. Replace this value by n²−1−(ni+j) when the residues of i and j modulo four agree or sum to three. The replaced cells are closed under central reflection, so the result remains a permutation. In any row the selected columns are half of the columns and symmetric under reflection. Their original sum is therefore half the row sum. Complementing them makes the new sum n(n²−1)/2. The column argument is identical.
- For n = 2m with m = 2k+1 ≥ 3, put the odd square of order m into all four quadrants. Add multiples of m² according to the two block rows (0,2) and (3,1). Swap corresponding top and bottom entries in the first k columns on the left and final k−1 columns on the right. Columns retain their sums. Each top row gains (3k−(k−1))m² = m³, and the corresponding bottom row loses that much. The initial gap was 2m³. This equalizes all row sums, and equal column sums must have the same value by the total.

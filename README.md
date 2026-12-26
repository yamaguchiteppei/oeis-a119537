# OEIS A119537: a(n) = 0 for n > 7

Conjecture: Robert G. Wilson v, Jun 07 2006.
This note was prepared with AI assistance (Claude). Check it yourself before citing it.

## Statement

Let b(m) = A000115(m), m >= 0, be the number of partitions of m into parts 1, 2, 5.
Let M_n be the n X n matrix whose row i, column j entry (i, j = 0..n-1) is b(n*i + j),
and a(n) = det M_n. Then a(n) = 0 for all n >= 8. (a(7) = 343, so 7 is sharp.)

## Proof

20*b(m) = (m+4)^2 + c(m), where c depends only on m mod 10. More precisely,
1/((1-x)(1-x^2)(1-x^5)) has a pole of order 3 at x = 1 and simple poles at x = -1 and at
the primitive 5th roots of unity, so b(m) = (quadratic in m) + A*(-1)^m + (period 5).

Write R_i for row i and let T replace m by m + n, so T takes R_i to R_{i+1}.

**n >= 9.** Apply (T-1)^2 (T+1) (T^5-1) to b.

- The quadratic part is killed by the three factors T-1, T-1, T^5-1 (each lowers the degree).
- A*(-1)^m is killed by T-1 if n is even and by T+1 if n is odd.
- The period-5 part is killed by T^5-1, a shift by 5n.

Expanding, R_8 - R_7 - R_6 + R_5 - R_3 + R_2 + R_1 - R_0 = 0.
Rows 0..8 exist because n >= 9, so det M_n = 0.

**n = 8.** Here T is a shift by 8, so T-1 already kills A*(-1)^m and the factor T+1 is not
needed. (T-1)^2 (T^5-1) gives R_7 - 2 R_6 + R_5 - R_2 + 2 R_1 - R_0 = 0, so det M_8 = 0. QED

## Formal verification

`A119537.lean` (Lean 4.29.0, no Mathlib, no `sorry`) proves both row relations:
`row_relation` for all n and j, and `row_relation_eight` for n = 8, j = 0..7.

    lean A119537.lean

Not formalized: the standard fact that a square matrix with linearly dependent rows has
determinant 0, and the identification of the recursive function `D` with A000115
(sum over the number of 5s used; r has floor(r/2)+1 partitions into parts 1 and 2).

---

## 日本語での要点

1. b(m) は「m の2次式」「(-1)^m の定数倍」「周期5の数列」の和です。
2. 行を1つ下げることは、m を n だけずらすことと同じです。
3. ずらして引く操作を組み合わせると、上の3つの部分がすべて消えます。
4. 消えた結果が「行どうしの足し引きで 0 になる式」なので、行列式は 0 です。

自分で確かめるには、n = 9 の行列を作り、R8 - R7 - R6 + R5 - R3 + R2 + R1 - R0 が
全列で 0 になることを計算してみてください。

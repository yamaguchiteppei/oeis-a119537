# When are matrices of consecutive denumerants singular?

A proof of the conjecture in [OEIS A119537](https://oeis.org/A119537), a generalization to
arbitrary parts, and a Lean 4 verification. [日本語版はこちら](README.ja.md)

## The conjecture

Let $b(m)$ be the number of partitions of $m$ into parts 1, 2 and 5
([A000115](https://oeis.org/A000115)), and write $b(0), \dots, b(n^2-1)$ row by row into an
$n \times n$ matrix $M_n$. The determinants begin

> 1, 0, −3, −3, 0, −54, 343, 0, 0, 0, …

In 2006 Robert G. Wilson v conjectured that $\det M_n = 0$ for all $n > 7$. **This is true.**

## The general result

Let $a_1, \dots, a_k$ be positive integers (repeats allowed) with sum $s$. Let $b(m)$ be the number
of partitions of $m$ into these parts, so $\sum_m b(m)x^m = \prod_i (1-x^{a_i})^{-1}$, and let
$M_n = \big(b(ni+j)\big)_{0 \le i,j < n}$.

**Theorem 1.** $\det M_n = 0$ for every $n > s$.

**Theorem 2.** For $n \ge s$,

$$\mathrm{rank} M_n = \sum_{\mu} \max\lbrace  e(\zeta) : \zeta^n = \mu  \rbrace,$$

where $e(\zeta)$ is the number of $i$ with $\zeta^{a_i} = 1$, and $\mu$ runs over the distinct $n$-th
powers of the roots of unity $\zeta$ with $e(\zeta) > 0$.

**Corollary.** $\det M_s \ne 0$ if and only if $\gcd(s,  a_1 a_2 \cdots a_k) = 1$.

For the parts 1, 2, 5 we have $s = 8$. Theorem 1 covers $n \ge 9$. Since $\gcd(8, 10) = 2$, the
corollary gives $\det M_8 = 0$. As $\det M_7 = 343$, the bound in the conjecture is sharp.

| parts | $s$ | $\gcd(s, \prod a_i)$ | $\det M_s$ | $\det M_n$ for $n > s$ |
|---|---|---|---|---|
| 1, 2 | 3 | 1 | −3 | 0 |
| 1, 2, 3 | 6 | 6 | 0 | 0 |
| 1, 2, 4 | 7 | 1 | 2401 | 0 |
| 1, 2, 5 | 8 | 2 | 0 | 0 |
| 1, 5, 10, 25 (US coins) | 41 | 1 | nonzero | 0 |

## Proofs

**Theorem 1.** Let $E$ be the shift $(Ef)(m) = f(m+1)$. From the generating function,
$\prod_i (E^{a_i} - 1)  b = 0$. Since $x^{a} - 1$ divides $x^{na} - 1$, also
$\prod_i (E^{n a_i} - 1)  b = 0$. Put $T = E^n$, which moves down one row of $M_n$. Expanding
$\prod_i (T^{a_i} - 1)$, a monic polynomial of degree $s$, gives an integer relation that expresses
row $s$ through rows $0, \dots, s-1$. These rows all exist when $n > s$, so $\det M_n = 0$. ∎

For the parts 1, 2, 5 the relation is
$R_8 - R_7 - R_6 + R_5 - R_3 + R_2 + R_1 - R_0 = 0$: the rows satisfy the same recurrence as $b$.

**Theorem 2.** By partial fractions $b(m) = \sum_\zeta p_\zeta(m) \zeta^m$ for $m \ge 0$, where
$\deg p_\zeta = e(\zeta) - 1$ exactly. Let $V$ be the $s$-dimensional space spanned by the sequences
$m^i \zeta^m$ with $0 \le i < e(\zeta)$. It is the solution space of a recurrence of order $s$, so for
$n \ge s$ a sequence in $V$ is determined by its first $n$ terms. Row $i$ of $M_n$ consists of the
first $n$ terms of $T^i b$. Hence $\mathrm{rank} M_n = \dim \mathrm{span}\lbrace T^i b : 0 \le i < n \rbrace$.

Applying $T - \zeta^n$ to $p(m)\zeta^m$ gives $\zeta^n (p(m+n) - p(m)) \zeta^m$, which lowers the degree
of $p$ by exactly one. So the $\zeta$-component of $b$ is killed by $(T - \zeta^n)^j$ exactly when
$j \ge e(\zeta)$, and the minimal polynomial of $b$ under $T$ is
$\prod_\mu (x - \mu)^{\max\lbrace e(\zeta) : \zeta^n = \mu \rbrace}$. Its degree is at most $s \le n$, and it equals the
dimension above. ∎

**Corollary.** Since $\sum_\zeta e(\zeta) = s$, the rank of $M_s$ is $s$ exactly when
$\zeta \mapsto \zeta^s$ is injective on the poles. If $\gcd(s, a_i) = 1$ for all $i$ and
$\zeta^s = \xi^s$ with $\zeta^{a_i} = \xi^{a_j} = 1$, then the order of $\zeta/\xi$ divides both $s$ and
$a_i a_j$, so $\zeta = \xi$. If $d = \gcd(s, a_i) > 1$, then a primitive $d$-th root of unity and $1$ have
the same $s$-th power. ∎

## Verification

| | Lean 4 | `verify.py` |
|---|---|---|
| Conjecture A119537, all $n > 7$ | ✅ `Denumerant.A119537` | $n \le 30$ |
| Theorem 1, all parts and all $n > s$ | ✅ `Denumerant.singular_of_sum_lt` | ✅ sampled |
| Theorem 2 and the corollary | not formalized | ✅ sampled |

`verify.py` uses exact arithmetic on all 129 multisets of at most four parts, each at most 7, with
$s \le 12$ (645 pairs of parts and $n$).

The Lean file uses only the core library, without Mathlib or `sorry`. It proves that *every* function
of the rows that is linear in each row and vanishes when two rows agree is zero on $M_n$. That the
determinant is such a function is standard and is not proved in the file.

```sh
lean A119537.lean     # Lean 4.29.0, about 20 seconds
python3 verify.py     # Python 3.8+, no dependencies
```

## Status and AI use

- The proofs, code and text were written with Claude (Anthropic). They have not been peer reviewed.
- The tools are standard facts about linear recurrences. We found no earlier proof of the A119537
  conjecture in the OEIS entry, two public collections of OEIS proofs, or a web search
  (December 2026), but the search was not exhaustive. If you know a reference, please open an issue.

Maintained by [@yamaguchiteppei](https://github.com/yamaguchiteppei), Ehime University.

## References

- OEIS Foundation, [A119537](https://oeis.org/A119537): Determinant of n X n matrices of first n^2
  denumerants. Sequence by Jonathan Vos Post (2006), conjecture by Robert G. Wilson v (2006).
- OEIS Foundation, [A000115](https://oeis.org/A000115): Denumerants, expansion of
  1/((1-x)(1-x^2)(1-x^5)).

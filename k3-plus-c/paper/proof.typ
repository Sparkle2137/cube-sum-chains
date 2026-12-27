#set document(title: "Rows of 1, ..., n whose neighbour sums are k^3 + c", author: "Ahmet Ertürk")
#set page(paper: "a4", margin: (x: 2.3cm, y: 2.2cm), numbering: "1")
#set text(size: 10.5pt, lang: "en")
#set par(justify: true)
#set heading(numbering: "1.")
#show heading: set block(above: 1.3em, below: .7em)
#let thm(kind, body) = block(width: 100%, inset: (x: 9pt, y: 7pt), stroke: (left: 1.5pt + rgb("#3b5b92")), fill: rgb("#f5f7fb"), breakable: false)[*#kind.* #body]
#let proof(body) = block(width: 100%)[_Proof._ #body #h(1fr) $square$]
#let small = json("small_table.json")
#let fam = json("family.json")
#let hv(x) = if calc.rem(x, 2) == 0 [#if x < 0 [−]#calc.abs(calc.quo(x, 2))] else if x < 0 [−#(-x)/2] else [#x/2]

#align(center)[
  #text(16pt, weight: "bold")[Rows of $1, dots, n$ whose neighbour sums are $k^3 + c$]
  #v(.2em)
  #text(12pt)[Ahmet Ertürk, with Claude (Anthropic)]
  #v(-.3em)
  #text(10pt)[Contact: ahmet.erturk\@ug.bilkent.edu.tr]
  #v(-.2em)
  28 December 2026
]

#block(width: 100%, inset: (x: 1.2cm))[#text(9.5pt)[_Computer-assisted proof, not peer reviewed. Everything except the base computation (101 million paths, checked by C and C++ programs) is checked in Lean 4. The proof, the programs and the Lean code were produced largely with Claude (Anthropic); the author chose the problem and directed the work. Section 9 lists what is proved by hand and what is checked by computer._]]

Throughout, $c >= 0$ and $k >= 0$ are integers. A _$c$-row_ of $1, dots, n$ is an arrangement of these numbers in a row such that every two neighbours sum to $k^3 + c$ for some $k >= 0$. Let
$ N(c) = 385 " for " 0 <= c <= 40, quad N(c) = 295 " for " 41 <= c <= 77, quad N(c) = 217 " for " 78 <= c <= 89. $

#thm("Theorem 1")[Let $c >= 0$ and $n >= 2$.
+ If $c >= 90$, then $1, dots, n$ has a $c$-row if and only if $n >= c - 1$.
+ If $c <= 89$, then $1, dots, n$ has a $c$-row for every $n >= N(c)$ and has none for $n = N(c) - 1$. The numbers $n < N(c)$ that have a $c$-row are listed in Appendix A.]

*Background.* Berlekamp and Guy @bg asked for such rows when the neighbour sums are squares, cubes or other special numbers, and expected them to exist for all sufficiently large $n$, also for other powers and for polynomials. According to Jacobson, Scheidler and Williams @jsw, Guy believed this for every "reasonable" polynomial; in 2020 they described all cases except the squares as open. Gerbicz @gerbicz proved the case of squares in 2018. Jandhyala @jan proved the cases of triangular and of generalised pentagonal numbers. For cubes ($c = 0$), the smallest row, $n = 305$, is due to G. Resta @puzzle (see also @oeis), Nouvier @psg computed circles for $473 <= n <= 10000$, and the complete answer for rows and circles is proved in @cubes. The analogous question for the sums $k^2 + c$ is treated in @squares.

*What is used from earlier work.* The scheme of multiplying a row, shifting it, joining the pieces and using induction is Gerbicz's. Jandhyala @jan[Section 10] remarks that sets of sums closed under $s |-> lambda s + mu$ with $lambda$ odd and $mu$ even invite the same treatment, and that for cubes one needs a list of possible ends that reproduces itself. Since $27 (k^3 + c) - 26 c = (3k)^3 + c$, his remark covers $k^3 + c$ in principle. The even factor $8$, half-integers and two-sided sets are taken from @cubes. Extending a path by repeating a periodic part, as in Lemma 8, is close in spirit to the transfer matrix method, which White, Guy and Scheidler @wgs use for circles with prescribed differences.

= The shift

Subtract $c slash 2$ from every number. Then $1, dots, n$ becomes the set of all $x = 1 - c/2, 2 - c/2, dots, n - c/2$, and two numbers sum to $k^3 + c$ exactly when their shifted values sum to the cube $k^3$. The shifted values are integers if $c$ is even and lie in $ZZ + 1/2$ if $c$ is odd. So we ask for Hamiltonian paths on an interval $[-A, B]$ with cube sums, where
$ A = c/2 - 1, quad B = n - c/2, quad B - A = n - c + 1. $
In this form $c$ is no longer a parameter of the sums, only a bound of the interval. Zero counts as a cube.

#thm("Lemma 2")[If $2 <= n < c - 1$ there is no $c$-row. If $c >= 3$ and $n = c - 1$, or $c >= 2$ and $n = c$, there is one.]
#proof[A neighbour of the number $1$ is at least $c - 1$. This gives the first claim. For $n = c - 1$ take $1, n, 2, n - 1, 3, dots$; the sums are alternately $c$ and $c + 1$. For $n = c$ take $n, 1, n - 1, 2, dots$; the sums are alternately $c + 1$ and $c$.]

= Kinds and objects

Fix $h in {0, 1}$ and integers $a >= -1$ and $b >= 0$, and put $A = a + h/2$, $B = b + h/2$. All sets below consist of numbers in $ZZ + h/2$.
- _One-sided kinds._ The set is $[-A, B]$.
- _Two-sided kinds._ Let $alpha, beta in {0, 1}$. There are two sides, $L$ and $R$. Side $L$ carries $[-A, B]$ and side $R$ carries $[-A + alpha, B + beta]$. The same number on the two sides gives two different elements, written $x_L$ and $x_R$.
- _Cored kinds._ If $h = 0$ and $a >= 1$, there is also the kind in which $0$ is removed (from both sides).
So a kind is a tuple ($h$; one- or two-sided; $alpha, beta$; cored or not), and a set is given by a kind and the two integers $a, b$. We put
$ mu = b - a " for one-sided kinds," quad mu = b - a + min(alpha, beta) " for two-sided kinds". $
An _object_ is a sequence that contains every element of the set exactly once and in which consecutive elements sum to a cube $k^3$, $k >= 0$, and, for two-sided kinds, lie on different sides. Its first and last elements are its _ends_. Objects may be reversed. If $alpha = beta = 0$ the two sides may be exchanged.

= Lifting and splitting

#thm("Lemma 3 (lifting)")[In an object of a two-sided kind replace each $x_L$ by $8x + q$ on side $s$ and each $y_R$ by $8y - q$ on the other side $overline(s)$. Consecutive elements still sum to cubes and lie on different sides. The same holds for $x |-> 8x$ (sides kept, or without sides).]
#proof[$(8x + q) + (8y - q) = 8 (x + y) = 8k^3 = (2k)^3$.]

If the target set is one-sided, we lift in the same way and forget the sides.

#thm("Lemma 4 (splitting)")[Every set as in Section 2 is the disjoint union of the following lifted sets.
- _If $h = 0$:_ the lifts with $q in {1, 2, 3}$ of two-sided integer sets (for $s = L$ and for $s = R$ if the target is two-sided, for one choice of $s$ if it is one-sided); the lift by $x |-> 8x$ of an integer set (class $0$), and of a set with $h = 1$ (class $4$), both one- or two-sided like the target.
- _If $h = 1$:_ the lifts with $q in {1/2, 3/2, 5/2, 7/2}$ of two-sided integer sets, for $s$ as before.
Let $a', b'$ belong to one of the smaller sets. The smaller kind and $a'$ depend only on the target kind, $a$ and $b mod 8$; the difference $b' - floor(b slash 8)$ depends only on the target kind and $b mod 8$. If the target kind is fixed, the smaller kind and $a' - floor(a slash 8)$ depend only on $a mod 8$ and $b mod 8$ (for $a >= 12$, say). If the target is cored, its class $0$ is this lifted set without the zeros, and the other classes are as above. The set that is lifted to class $0$ is then the cored set of the same $alpha', beta', a', b'$ if $a' >= 1$. If $a' = 0$ (this happens only for $1 <= a <= 7$), it is the uncored set with $alpha = 0$ and $a = -1$ in place of $alpha'$ and $a'$, and with the same $beta', b'$ (see also Lemma 5). Moreover, for the values $a', b'$ before this replacement, $a' >= -1$ and
$ mu' >= floor(mu slash 8), quad quad floor((a - 4) slash 8) <= a' <= (a + 4) slash 8, quad quad b' >= floor((b - 4) slash 8). $]
#proof[Every integer is uniquely $8x + rho$ with $rho in {0, plus.minus 1, plus.minus 2, plus.minus 3}$ and $x$ an integer, or $8x$ with $x in ZZ + 1/2$; every element of $ZZ + 1/2$ is uniquely $8x + rho$ with $rho in {plus.minus 1/2, plus.minus 3/2, plus.minus 5/2, plus.minus 7/2}$. So the classes form a partition, and it remains to recognise them.

Let $A_L = A$, $A_R = A - alpha$, $B_L = B$, $B_R = B + beta$ (for one-sided targets $A_L = A_R = A$ and $B_L = B_R = B$). In a class with $q > 0$ the numbers $x$ and $y$ run over the integers with
$ -A_s <= 8x + q <= B_s, quad quad -A_overline(s) <= 8y - q <= B_overline(s). $
Hence $x in [-a', b']$ and $y in [-a' + alpha', b' + beta']$ with
$ a' = floor((A_s + q)/8), quad b' = floor((B_s - q)/8), quad a' - alpha' = floor((A_overline(s) - q)/8), quad b' + beta' = floor((B_overline(s) + q)/8). $
Here $(A_s + q) - (A_overline(s) - q) = 2q + (A_s - A_overline(s))$ lies in $[0, 8]$, because $1 <= 2q <= 7$ and $|A_s - A_overline(s)| <= 1$. So $alpha' in {0, 1}$, and $beta' in {0, 1}$ in the same way. For $x |-> 8x$ the bounds are those of $x, y in ZZ + h'/2$ with $-A_L <= 8x <= B_L$ and $-A_R <= 8y <= B_R$, and again $alpha', beta' in {0, 1}$.

All bounds are of the form $floor((a + "const")slash 8)$ or $floor((b + "const")slash 8)$, where the constant depends on the target kind and the class. This gives the statements on residues. The smallest value of $a'$ is that of class $4$, $floor((a - 4) slash 8)$, which is $-1$ or more for $a >= -1$; the same constant is the worst one for $b'$; and $A_s + q <= a + 4$.

Finally, $mu$ is the smaller one of $B_R - A_L$ and $B_L - A_R$ (for one-sided targets both are $B - A$). By the formulas, $(b' + beta') - a'$ is a difference of two rounded numbers, $floor(u slash 8) - floor(v slash 8) >= floor((u - v) slash 8)$ with $u - v = B_overline(s) - A_s >= mu$, and $b' - (a' - alpha')$ is one with $u - v = B_s - A_overline(s) >= mu$. So $mu' >= floor(mu slash 8)$. For $x |-> 8x$ the argument is the same.

For a cored target, $0$ is missing, and it belongs to class $0$. A cored target has $a >= 1$, so $a' >= 0$ in class $0$. If $a' = 0$, removing the zeros from $[0, b']$ and $[alpha', b' + beta']$ leaves $[1, b']$ and $[1, b' + beta']$, which is the uncored set named in the lemma. For one-sided targets the same holds without sides.]

#thm("Lemma 5 (removing zeros)")[Let $a' >= 0$. An integer two-sided set with parameters $a', b'$ is the union of its elements $0_L, 0_R$ (as far as they belong to it) and of a set without zeros. The latter is the cored set of the same $alpha', beta', a', b'$ if $a' >= 1$, and the set with $alpha = 0$, $a = -1$ and the same $beta', b'$ if $a' = 0$.]
The proof is immediate. The element $0_L$ lifts to $q$ on side $s$, and $0_R$ lifts to $-q$ on side $overline(s)$ (for class $0$: to $0$ on the same side).

= Families and gluing rows

For every $a >= -1$ we fix a finite list $cal(M)(a)$ of _members_: a member is a kind together with two ends. For $a <= 43$ the lists are in the file `members.txt` (6799 members in total). For $a >= 44$ let $cal(M)(a) = cal(F)$ be the list of 55 members in Appendix B, with one exception: $cal(M)(248)$ is $cal(F)$ without the member marked there by a star. All ends in $cal(F)$ lie between $-3$ and $16.5$.

A _gluing row_ for a member $M$ of $cal(M)(a)$ and a residue $t = b mod 8$ is a sequence of pieces $S_1, dots, S_K$. Each piece is the lift of an object with the ends of a member of $cal(M)(a')$, where $a'$ is the parameter of the class in question, or a single lifted zero. It is required that
+ the pieces are exactly the classes of Lemma 4, where a class with $q > 0$, or class $0$, may be replaced by its part without zeros and its zeros as in Lemma 5;
+ the last element of $S_i$ and the first element of $S_(i+1)$ sum to a cube and, if the target is two-sided, lie on different sides;
+ the first element of $S_1$ and the last element of $S_K$ are the ends of $M$.
Here and in Proposition 7 the convention of Lemmas 4 and 5 is used: whenever zeros are removed from a set with $a' = 0$, the piece is an object of the uncored kind with $alpha = 0$ and the parameter $a = -1$, so its ends must belong to a member of $cal(M)(-1)$. By Lemma 4 the kinds of the pieces and the values $a'$ depend only on the target kind, $a$ and $t$. The ends are fixed numbers. So a gluing row does not depend on $b$, and conditions 1 to 3 are a finite check. If moreover all $a'$ satisfy $a' >= 44$ and $a' != 248$, the row depends on $a$ only through $a mod 8$.

#thm("Lemma 6 (gluing)")[Let a gluing row for the member $M$ of $cal(M)(a)$ and for $b mod 8$ be given. If the objects used in it exist for the parameters $a', b'$ that belong to $a, b$, then the object $M$ exists for $a, b$.]
#proof[Write the pieces one after another. By Lemmas 4 and 5 every element occurs once. Inside a piece the sums are cubes by Lemma 3, at the joints by condition 2.]

#thm("Proposition 7 (computer)")[There is a gluing row for every $a >= -1$, every member of $cal(M)(a)$ and every residue of $b$ modulo $8$.]
The rows are in the file `rows.txt`: 54,392 rows for $-1 <= a <= 43$; 137,279 rows for $44 <= a <= 355$; 3520 rows, one for each member of $cal(F)$ and each pair of residues of $a$ and $b$, that hold for all $a >= 356$ outside $[1980, 1996]$; and 7480 rows for $1980 <= a <= 1996$, where $a' = 248$ can occur, so that the starred member must be avoided. (For $a >= 356$ all $a'$ are at least $44$, and $a' = 248$ is possible only for $1980 <= a <= 1995$, by Lemma 4.) The program `check_rows.py` checks conditions 1 to 3 and that the parts belong to the lists. For condition 1 it compares the sets element by element for one value of $b$ in each residue class.

= The strip: $mu$ bounded, $a$ unbounded

Lifting divides $mu$ by $8$, so it cannot be used for small $mu$. There we use paths that contain a periodic part which can be made longer.

*Patterns.* Let $p >= 1$. A _pattern_ $S$ of period $p$ gives to every $u in ZZ + h/2$ two different cubes $S(u) = {s, s'}$, with $S(u + p) = S(u)$. Its _strand graph_ $Gamma(S)$ has the vertices $u^+$ and $w^-$ for all $u, w in ZZ + h/2$ and the edges $u^+ - (u - s)^-$ for $s in S(u)$. The number $u$ (or $w$) is called the _height_ of $u^+$ (or $w^-$). We think of $u^+$ as the number $u$ and of $w^-$ as the number $-w$; the sum of the two numbers at an edge is the cube $s$. Assume
+ every vertex $w^-$ has exactly two edges, with different cubes;
+ on every connected component of $Gamma(S)$, moving along the component from $u^+$ until the first vertex $v^+$ with $v equiv u$ modulo $p$ gives $v = u plus.minus p$, and at that moment the walk continues with the same cube as at the start.
Then every component is a path that is infinite in both directions, and it is invariant under the shift of all heights by $p$. Orient it so that the heights grow in the long run. The _back-track_ of $S$ is the largest value of (height of $X$) $-$ (height of $Y$) for vertices $X$ before $Y$ on the same component; it is finite.

*Windows.* Let $P$ be an object on a set with parameters $a, b$. If the set is one-sided, one pattern is given; if it is two-sided, two patterns are given: the first one for positive numbers on side $R$ and negative numbers on side $L$, the second one for positive numbers on side $L$ and negative numbers on side $R$. The patterns have the same period $p$. Let $0 < T_1 < T_2$ be bounds with $T_2 < A - 1$, $T_2 < B$, in $ZZ + h/2$. The elements $x$ of the set with $T_1 <= |x| <= T_2$ form the _window_ $W$; the elements with $|x| < T_1$ are _low_, those with $|x| > T_2$ are _high_. An element of $W$ is a vertex of its strand graph (with height $|x|$). An edge of the strand graph is a _window edge_ if both its vertices have heights in $[T_1, T_2]$. If $x in W$ has a neighbour in the strand graph of height below $T_1$ (possibly negative), we say that $x$ is _open below_; if it has one of height above $T_2$, _open above_.

#thm("Lemma 8 (pumping)")[Suppose that
+ $T_2 - T_1$ is at least the back-track and at least the largest cube of each pattern;
+ no $x in W$ is both open below and open above;
+ every window edge is an edge of $P$ (its two elements are neighbours in $P$);
+ every other edge $x y$ of $P$ is of one of two types. _Low:_ each of $x, y$ is low, or in $W$ and open below. _High:_ each of $x, y$ is high, or in $W$ and open above, and $x, y$ have different signs.
Then for every $j >= 0$ there is an object of the same kind with the parameters $a + j p$, $b + j p$. If the ends of $P$ are low elements, it has the same ends.]
#proof[It is enough to go from $a, b$ to $a + p, b + p$ and to see that the hypotheses hold again with $T_2 + p$ in place of $T_2$.

Let $sigma$ be the map that adds $p$ to positive numbers and subtracts $p$ from negative numbers (sides are kept). The set with the parameters $a + p, b + p$ consists of the low elements, of the longer window $W^*$ (all elements of the new set with $T_1 <= |x| <= T_2 + p$; as $T_2 < A - 1$ and $T_2 < B$, all numbers with such an absolute value occur on each side), and of $sigma(x)$ for the high elements $x$. Define a graph $P^*$ on this set with the following edges: the low edges of $P$; $sigma(x) sigma(y)$ for the high edges $x y$ of $P$; and all edges of the strand graphs with both heights in $[T_1, T_2 + p]$. All sums are cubes: in a high edge the signs are different, so $sigma(x) + sigma(y) = x + y$. Sides are respected.

_Comparison of the window parts._ Consider one component $C$ of a strand graph, a path $dots, X_(-1), X_0, X_1, dots$ in its orientation, and let $ell$ be the number with height$(X_(i + ell)) = $ height$(X_i) + p$ for all $i$. Call $X_i$ _below_ if its height is less than $T_1$ and _above_ if it is more than $T_2$. No above vertex comes before a below vertex, since the drop of the height would be larger than $T_2 - T_1$, that is, larger than the back-track. Let $X_e$ be the last below vertex and $X_f$ the first above vertex; so $e < f$. As the heights of neighbours differ by a cube of the pattern, which is at most $T_2 - T_1$, the vertices $X_e, X_f$ are not neighbours. The window vertices of $C$ form segments of the path: some segments between two below vertices, all of them before $X_e$; some between two above vertices, all after $X_f$; and the segment $X_(e+1), dots, X_(f-1)$. If $T_2$ is replaced by $T_2 + p$, the above vertices become the $X_(i + ell)$ with $X_i$ above. Hence the segments between below vertices are the same as before, those between above vertices are shifted by $ell$, that is, by $sigma$, and the through segment becomes $X_(e+1), dots, X_(f - 1 + ell)$. Its first vertex is the same as before, and its last vertex is $sigma(X_(f-1))$.

So there is a bijection between the segments of $W$ and those of $W^*$. A segment vertex that is open below stays the same vertex and is open below again, one that is open above goes to its image under $sigma$ and is open above again. By hypothesis 2, $X_(e+1) != X_(f-1)$ and no other vertex is open on both sides.

_Conclusion._ By hypotheses 3 and 4, $P$ arises from its segments, its low and high elements, and the low and high edges. Low edges end at low elements or at vertices that are open below, high edges at high elements or at vertices that are open above. $P^*$ is put together in exactly the same way from the corresponding segments, the low elements and the $sigma$-images of the high elements. Only the lengths of the through segments differ. As $P$ is a path through all elements, so is $P^*$. The same description shows that the hypotheses hold for $P^*$ and $T_2 + p$. If the ends of $P$ are low, they are the ends of $P^*$.]

#thm("Proposition 9 (computer)")[
+ Let $6 <= mu <= 47$ and let $S(mu) <= 339$ be the number given in the file `strip_start.txt`. For every $a >= S(mu)$ and every member of $cal(F)$, the object with this member's ends exists for $a$ and the $b$ that belongs to $mu$.
+ Let $h in {0, 1}$, $2 <= b - a <= 5$ and $a >= 136$. Then the one-sided set with parameters $h, a, b$ has an object (no condition on the ends).]
This follows from Lemma 8 and 24,868 explicit paths in `strip.txt` and `strip_free.txt`, with periods $p$ between 7 and 12; for every member and every $mu$ there is a path for each residue of $a$ modulo $p$. The program `check_strip.py` checks each path from the definition and the hypotheses of Lemma 8, and `cover_strip.py` checks that all cases occur.

= The domain and the induction

*The domain $cal(D)$.* It is a set of triples (kind, $a$, $b$), where the kind occurs in $cal(M)(a)$. For $a >= 131$ the triple belongs to $cal(D)$ if $mu >= 6$. For $-1 <= a <= 130$ the allowed $b$ are listed in the file `domain.txt`; they are finitely many intervals and all $b >= b_0$, where $b_0 <= 660$ depends on the kind and $a$.

#thm("Theorem 10")[For every triple (kind, $a$, $b$) in $cal(D)$ and every member of this kind in $cal(M)(a)$ there is an object with the ends of the member.]

#thm("Proposition 11 (computer)")[Let $-1 <= a <= 1060$ and $b < 5400$. Every triple in $cal(D)$ satisfies at least one of the following.
+ _(base)_ For all members of the kind in $cal(M)(a)$ an explicit object was generated and checked.
+ _(strip)_ $6 <= mu <= 47$ and $a >= S(mu)$.
+ _(rows)_ For all members of the kind, all pieces of the gluing row of Proposition 7 have triples in $cal(D)$.]
The base consists of 101,074,906 paths with 436,783,162,119 elements written by the program `gen_base`, one after another, and of 43,137 paths for the few sets that this run left incomplete (41,873 paths found by the exact search `patch`, and 1264 by a second run of `gen_base` with other parameters). The separate program `check_base`, which shares no code with these programs, reads all paths and checks each one from the definition. The paths of `gen_base` are not stored, because they would take close to a terabyte; the generator is deterministic and can be run again. The paths of `patch` are stored in `patch.bin`. The program `check_closure.py` combines the results.

#proof[(of Theorem 10) Induction on $a + b$. If $a <= 1060$ and $b < 5400$, use Proposition 11; in case 3 the pieces have smaller $a' + b'$, so the objects exist by induction, and Lemma 6 applies. If $a <= 1060$ and $b >= 5400$, use the gluing rows. By Lemma 4 the pieces have $b' >= 674$ and $a' <= 133$. If $a' <= 130$ then $b' >= b_0$, and if $a' >= 131$ then $mu' >= 674 - 133 >= 6$. So they lie in $cal(D)$. (Their kinds occur in $cal(M)(a')$ because the gluing row uses members of $cal(M)(a')$.) If $a > 1060$ and $mu <= 47$, use Proposition 9. If $a > 1060$ and $mu >= 48$, use the gluing rows: $a' >= floor((a - 4) slash 8) >= 132$ and $mu' >= 6$ by Lemma 4, so the pieces lie in $cal(D)$.]

= Proof of Theorem 1 for $n >= N(c)$ and for $c >= 90$

Let $n >= c + 1$; the smaller $n$ are settled by Lemma 2. We need an object on the one-sided set $[-A, B]$ of Section 1.

*Odd $c$.* Here $h = 1$, $a = (c - 3) slash 2$, $b = n - (c + 1) slash 2$. The one-sided kind with $h = 1$ occurs in every $cal(M)(a)$. So there is a $c$-row whenever the triple lies in $cal(D)$.

*Even $c >= 4$.* Here $h = 0$, $a = c/2 - 1 >= 1$, $b = n - c/2$, and the set contains $0$. If the cored one-sided kind has an object with an end $1$ or $8$, we put $0$ next to this end; the sum is $1$ or $8$. The list $cal(F)$ contains the member with ends $1, 2$. For $1 <= a <= 43$ some $cal(M)(a)$ contain no such member. This concerns 16 values of $a$; for these, and for $a = -1$ with the uncored kind, we need objects with the ends $1, 2$ as well. They exist for all $b$ of the domain: `rows_top.txt` contains gluing rows for them whose pieces are members of the lists, and 78,678 explicit paths cover all $b$ for which a piece would not lie in $cal(D)$. (For $b >= 5400$ the argument is the one of Theorem 10.)

*$c = 0$ and $c = 2$.* For $c = 0$ the set is $[1, n]$, the uncored one-sided kind with $a = -1$. For $c = 2$ it is $[0, n - 1]$; we take an object on $[1, n-1]$ with ends $1, 2$ and put $0$ next to $1$.

*What is left.* For $c >= 264$ we have $a >= 131$ and the triple lies in $cal(D)$ if $n >= c + 5$. For $c >= 274$ we have $a >= 136$, and Proposition 9 (2) settles $c + 1 <= n <= c + 4$. So for $c >= 274$ Theorem 1 is proved. For $c <= 273$ finitely many pairs $(c, n)$ with $n >= N(c)$ (where we put $N(c) = c - 1$ for $c >= 90$) are not covered by the domain. For each of these 25,936 pairs the file `free_rows.txt` contains an explicit $c$-row. The program `check_free.py` checks these rows and that no pair is missing.

= Small $n$ for $c <= 89$

For $c <= 89$ and $2 <= n < N(c)$ there are 29,124 pairs. For 9616 of them `free_rows.txt` contains a $c$-row. For the other 19,508 pairs, listed in `none.txt`, an exhaustive search (`small.cpp`) shows that there is none. The search works with the graph on $0, 1, dots, n$ in which $0$ is joined to all numbers, and looks for a Hamiltonian cycle. It branches on edges and uses only these deductions: a vertex with two chosen edges loses its other edges; if a vertex has only two edges left, both are chosen; an edge that would close a cycle too early is removed; the remaining graph must have no cut vertex. At most 3,188,819 nodes were needed for one pair.

For $n = N(c) - 1$ no search is necessary: some number has no possible neighbour, or at least three numbers have at most one. A second search program, `none2.cpp`, written separately, gives the same answer for all 19,508 pairs.
Appendix A lists the result. This completes the proof of Theorem 1. $square$

= What is proved by hand and what by computer

#set par(justify: false)
#table(columns: (1.1fr, 1fr), align: left, stroke: .4pt, inset: 5pt,
  [*by hand*], [*checked by computer (program)*],
  [shift, zigzag rows, lower bound (Sections 1, 2)], [Proposition 7: 202,671 gluing rows (`check_rows.py`)],
  [lifting, splitting, gluing (Lemmas 3 to 6)], [Proposition 9: 24,868 strip paths (`check_strip.py`, `cover_strip.py`)],
  [pumping (Lemma 8)], [base of Proposition 11: 101,118,043 paths (`check_base.cpp`)],
  [induction (Theorem 10)], [Proposition 11, combination (`check_closure.py`)],
  [end of the proof (Section 7)], [rows for single pairs $(c, n)$ (`check_free.py`)],
  [], [no rows for 19,508 pairs (`small.cpp` and `none2.cpp`, exhaustive searches)],
)
#set par(justify: true)
The programs that found the family, the gluing rows and the paths are heuristic and are not part of the proof.

*Second checks.* The folder `second-check` contains further programs, written separately from those in the table. They confirm all gluing rows; the closure of the induction, triple by triple, from the reports on the base; and all 24,868 strip paths, by building the longer paths of Lemma 8 for $j = 1, 2, 3$ and checking them from the definition. Of the 19,508 pairs without a row, 17,851 are settled by counting (some number has no possible neighbour, or at least three numbers have at most one); for the other 1657 a general constraint solver (OR-Tools CP-SAT) also finds that there is no row. All 48 parts of the base  and the additional paths of Proposition 11 and Section 7 were generated again and read by a second checker (`check_base2.c`), with identical reports.

*Lean.* The folder `lean` contains a Lean 4 development (Lean 4.33.0, no Mathlib, no `sorry`, no `native_decide`, only the three standard axioms). The following is proved there without any hypothesis: there is no row for $2 <= n < c - 1$; for $c >= 680$ and $2 <= n <= c + 46$ a row exists if and only if $n >= c - 1$; the 35,552 single rows of Section 7 and Appendix A exist; and none of the 19,508 pairs without a row in Appendix A has one. So Appendix A is completely checked in Lean. For the 1657 pairs that are not settled by counting, the Lean proof uses certificates instead of a search: weights of the numbers, bounds for the number of neighbour pairs inside some sets, and for 48 pairs a distinction of at most 9 cases. Theorem 1 (1), and the statements of Theorem 1 (2) on $n >= N(c)$ and $n = N(c) - 1$, are proved in Lean from one hypothesis, `BaseHolds`. It says that the paths of the base computation (Proposition 11 and Section 7) exist. This hypothesis is stated in full in Lean, but it is checked only by the two C and C++ programs `check_base.cpp` and `check_base2.c`. The gluing rows, the strip paths, the induction and its closure are all checked in Lean. Lemma 8 has a slightly different form there: the periodic blocks are given explicitly with each path.

*Not claimed.* The proof has not been reviewed by anybody outside this project. The base computation is not checked in Lean, so Theorem 1 as a whole is not a Lean theorem. We searched the literature in December 2026 and found no earlier proof of Theorem 1. The search was not exhaustive: zbMATH, MathSciNet and Google Scholar were not searched, and the mersenneforum thread @gerbicz and a related MathOverflow question @mo could not be opened, so for Gerbicz's proof we rely on the descriptions in @bg and @jan.

#[
#set text(9pt)
#set par(spacing: .75em)
#bibliography("refs.yml", title: "References", style: "ieee")
]

#pagebreak()
#heading(numbering: none)[Appendix A. The $n < N(c)$ with a $c$-row, $c <= 89$]
#set text(8.5pt)
#table(columns: (auto, auto, 1fr), stroke: .3pt, inset: 3pt, align: (right, right, left), [$c$], [$N(c)$], [$n < N(c)$ with a $c$-row],
  ..small.map(r => ([#r.at(0)], [#r.at(1)], [#r.at(2).map(x => if x.at(0) == x.at(1) [#x.at(0)] else [#x.at(0)–#x.at(1)]).join(", ")])).flatten())
#set text(10.5pt)
#heading(numbering: none)[Appendix B. The family $cal(F)$]
For each kind the pairs of ends. "sides" gives $alpha, beta$ for two-sided kinds.
#set text(9pt)
#let kinds = fam.map(w => w.slice(0, 5)).dedup()
#table(columns: (auto, auto, auto, 1fr), stroke: .3pt, inset: 4pt, align: left, [$h$], [sides], [cored], [ends],
 ..kinds.map(k => ([#k.at(0)], if k.at(1) == 1 [$alpha = #k.at(2), beta = #k.at(3)$] else [one-sided], if k.at(4) == 1 [yes] else [no],
   [#fam.filter(w => w.slice(0, 5) == k).map(w => { let e(v, s) = if k.at(1) == 1 [#hv(v)#sub[#if s == 0 [L] else [R]]] else [#hv(v)]; let star = k == (0,1,1,1,1) and w.at(6) == 6 and w.at(8) == 6; [(#e(w.at(6), w.at(7)), #e(w.at(8), w.at(9)))#if star [\*]] }).join([, ])])).flatten())

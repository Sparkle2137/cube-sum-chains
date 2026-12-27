#set document(title: "Rows and circles of 1, ..., n with cube neighbour sums", author: "Ahmet Ertürk")
#set page(paper: "a4", margin: (x: 2.3cm, y: 2.2cm), numbering: "1")
#set text(size: 10.5pt, lang: "en")
#set par(justify: true)
#set heading(numbering: "1.")
#show heading: set block(above: 1.3em, below: .7em)
#show table: set block(breakable: false)
#let thm(kind, body) = block(width: 100%, inset: (x: 9pt, y: 7pt), stroke: (left: 1.5pt + rgb("#3b5b92")), fill: rgb("#f5f7fb"))[*#kind.* #body]
#let proof(body) = block(width: 100%)[_Proof._ #body #h(1fr) $square$]
#let data = json("data.json")
#let base = json("base.json")

#let circ = json("circle_rows.json")

#align(center)[
  #text(16pt, weight: "bold")[Rows and circles of $1, dots, n$ with cube neighbour sums]
  #v(.2em)
  #text(12pt)[Ahmet Ertürk, with Claude (Anthropic)]
  #v(-.3em)
  #text(10pt)[Contact: ahmet.erturk\@ug.bilkent.edu.tr]
  #v(.1em)
  27 December 2026
]

#block(width: 100%, inset: (x: 1.2cm))[#text(9.5pt)[_Computer-assisted proof, not peer reviewed. Theorems 1 and 2 are checked in Lean 4. The proof, the programs and the Lean code were produced largely with Claude (Anthropic); the author chose the problem and directed the work. We found no earlier proof, but the search was not exhaustive (Section 11)._]]

#thm("Theorem 1 (circles)")[Let $n >= 3$. The numbers $1, 2, dots, n$ can be arranged in a circle so that every two neighbours sum to a perfect cube if and only if $n >= 473$.]

#thm("Theorem 2 (rows)")[Let $n >= 2$. The numbers $1, 2, dots, n$ can be arranged in a row so that every two neighbours sum to a perfect cube if and only if $n = 305$, $n = 333$ or $n >= 385$.]

Berlekamp and Guy @bg expected such rows and circles to exist for all sufficiently large $n$ and gave no proof. Nouvier @psg conjectured Theorem 1. Section 10 compares the results with earlier work.

*How the parts are known.*
#table(columns: (1.15fr, 1fr, auto), align: left, stroke: .4pt, inset: 5pt,
  [*part*], [*how it is known*], [*in Lean*],
  [lifting, splitting, joining, induction (Sections 3–7)], [by hand], [yes],
  [360 joining rows and 64 cyclic rows], [finite check for all sizes at once; printed in Appendices B and C], [yes],
  [base cases: #base.paths paths ($1000 <= n <= 8003$) and 63,031 circles ($1000 <= n <= 64030$)], [explicit data, checked by computer], [yes],
  [circles for $473 <= n <= 999$], [explicit data of F. Nouvier @psg, checked by computer], [yes],
  [no circle for $n <= 472$], [by hand, with six numbers (Proposition 16)], [yes],
  [rows for $n = 305, 333$ and $385 <= n <= 472$], [explicit data, checked by computer], [yes],
  [no row for the other $n <= 384$], [counting and cuts, checked by computer (Proposition 17)], [yes],
)

= Idea

If $x + y = k^3$, then for every $r$
$ (8x + r) + (8y - r) = 8 k^3 = (2k)^3 . $
So a chain on a set of small numbers gives chains on residue classes modulo $8$ of larger numbers: $x |-> 8x + r$ and $y |-> 8y - r$ must alternate along the chain. The alternation is recorded by giving each number a _side_, $L$ or $R$. The class $4$ modulo $8$ consists of the numbers $8h$ with $h$ a half-integer, so chains of half-integers are needed too. This leads to seven kinds of chains. A chain of size about $n$ of each kind is glued from chains of size about $n slash 8$, and the gluing only uses the _ends_ of the smaller chains. Everything therefore reduces to a finite list of end pairs that reproduces itself for each residue of $n$ modulo $8$.

= Objects

A _cube_ is $k^3$ with $k >= 1$. For an integer $n >= 1$ the _ground set of size $n$_ of each kind is:

#align(center, table(columns: 4, align: (center, left, left, left), stroke: .4pt, inset: 5pt,
  [*kind*], [*side $L$*], [*side $R$*], [*ends*],
  [$A$], table.cell(colspan: 2)[${1, 2, dots, n}$, no sides], [any two],
  [$H$], table.cell(colspan: 2)[${1/2, 3/2, dots, n - 1/2}$, no sides], [any two],
  [$D$], [${1, dots, n}$], [${1, dots, n}$], [one in $L$, one in $R$],
  [$C$], [${0, 1, dots, n}$], [${1, dots, n + 1}$], [one in $L$, one in $R$],
  [$Z$], [${0, 1, dots, n}$], [${1, dots, n}$], [both in $L$],
  [$B$], [${1/2, dots, n - 1/2}$], [${1/2, dots, n - 1/2}$], [one in $L$, one in $R$],
  [$U$], [${1/2, dots, n + 1/2}$], [${1/2, dots, n - 1/2}$], [both in $L$],
))

In the kinds with sides, the same number on side $L$ and on side $R$ counts as two different elements, written $x_L$ and $x_R$.

An _object_ of kind $T$ and size $n$ with ends $(a, b)$ is a sequence that starts at $a$, ends at $b$, contains every element of the ground set exactly once, and in which any two consecutive elements sum to a cube and, in the kinds with sides, lie on different sides. Reversing an object gives an object with the ends exchanged. An object of kind $A$ and size $n$ is exactly a row of $1, dots, n$ with cube neighbour sums.

*The family.* Let $cal(F)$ be the list of 45 pairs (kind, ends) in Appendix A; its members are numbered $0, dots, 44$. All ends are at most $91.5$. For $n >= 1$ let $P(n)$ be the statement:

#align(center)[_for every member of $cal(F)$ there is an object of size $n$ of that kind with those ends._]

Member 43 is kind $A$ with ends $10$ and $80$. So if $P(n)$ holds for all $n >= 1000$, then rows exist for all these $n$. Sections 3 to 5 prove this. Sections 6 and 7 use the same family to build circles.

= Lifting and splitting with the factor 8

#thm("Lemma 3 (lifting)")[Let $S$ be an object of a kind with sides, $q$ an integer or half-integer and $s in {L, R}$; let $overline(s)$ be the other side. Replace each $x_L$ in $S$ by $8x + q$ on side $s$ and each $y_R$ by $8y - q$ on side $overline(s)$. In the new sequence consecutive elements lie on different sides and sum to a cube. The same holds without sides for $x |-> 8x$ applied to an object of kind $A$ or $H$.]
#proof[Consecutive elements of $S$ are some $x_L, y_R$ in one of the two orders, with $x + y = k^3$. Their images have different sides and sum to $8x + q + 8y - q = 8k^3 = (2k)^3$. For $A$ and $H$ take $q = 0$.]

We say "the lift of $S$ with shift $q$ and first side $s$". When the target kind has no sides ($A$ or $H$), we lift in the same way and then forget the sides; sums are not affected.

#thm("Lemma 4 (splitting)")[Let $n' >= 20$, and let $T$ be one of the seven kinds. The ground set of kind $T$ and size $n'$ is the disjoint union of the lifted ground sets given below. Each lifted set has size at least $floor((n' - 4) slash 8)$ and less than $n'$, and for $n' = 8m + t$ with $0 <= t <= 7$ its kind and the difference (size $- m$) depend only on $t$.]

_The pieces._ Let $Lambda_L, Lambda_R$ be the largest elements on the two sides of the target ground set (if there are no sides, both are the largest element). Then $Lambda_R - Lambda_L$ is $1$ for $C$, $-1$ for $U$ and $0$ otherwise.

+ _Kinds with integers ($A, C, D, Z$), residue $r in {1, 2, 3}$._ On one side the elements $8x + r$, on the other side the elements $8y - r$.
+ _Kinds with integers, multiples of $8$._ Elements $8x$ with $x$ an integer.
+ _Kinds with integers, residue $4$._ Elements $8h$ with $h$ a half-integer.
+ _Kinds with half-integers ($B, H, U$), residue $r in {1/2, 3/2, 5/2, 7/2}$._ On one side the elements $8x + r$, on the other side the elements $8y - r$, with $x, y$ integers.

#proof[
Every integer is uniquely $8x + rho$ with $rho in {0, plus.minus 1, plus.minus 2, plus.minus 3}$, $x$ an integer, or $8h$ with $h$ a half-integer. Every half-integer is uniquely $8x + rho$ with $rho in {plus.minus 1/2, plus.minus 3/2, plus.minus 5/2, plus.minus 7/2}$. So the classes above, taken for both choices of which side carries $8x + r$ when there are sides, partition the ground set. It remains to recognise each class.

_Cases 1 and 4._ Let the elements $8x + r$ lie on side $s$ and $8y - r$ on side $overline(s)$. The smallest element of a ground set is $0$, $1/2$ or $1$, so $x$ runs over $0, 1, dots, X$ with $X = floor((Lambda_s - r) slash 8)$ and $y$ runs over $1, dots, Y$ with $Y = floor((Lambda_(overline(s)) + r) slash 8)$. The difference of the two numerators is $delta = 2r + (Lambda_(overline(s)) - Lambda_s)$, and we claim $0 <= delta <= 8$:
- For $A, D, Z, B, H$ we have $delta = 2r in [1, 7]$.
- For $C$ we have $r in {1, 2, 3}$ and $delta = 2r plus.minus 1 in [1, 7]$.
- For $U$ we have $r in {1/2, dots, 7/2}$ and $delta = 2r plus.minus 1 in [0, 8]$.
Hence $Y - X in {0, 1}$. If $Y = X$, the class is the lift, with shift $r$ and first side $s$, of the ground set of $Z$ of size $X$. If $Y = X + 1$, it is the lift of the ground set of $C$ of size $X$.

_Case 2._ For $A$, $D$, $Z$ this is the lift with shift $0$ of $A$, $D$, $Z$ of size $floor(n' slash 8)$. For $C$ the element $x$ runs over $0, dots, floor(n' slash 8)$ on side $L$ and over $1, dots, floor((n' + 1) slash 8)$ on side $R$, which is the ground set of $C$ if $n' equiv 7$ modulo $8$ and of $Z$ otherwise.

_Case 3._ For $A$ this is the lift of $H$, for $D$ and $Z$ it is the lift of $B$, both of size $floor((n' + 4) slash 8)$. For $C$ the bounds are $h <= n' slash 8$ on side $L$ and $h <= (n' + 1) slash 8$ on side $R$. The two sides are equal, and we have $B$, unless $n' equiv 3$ modulo $8$; then side $R$ has one more element and the class is the lift of $U$ with first side $R$ and size $(n' - 3) slash 8$.

_Sizes._ In all cases the size is $floor((Lambda_s - r) slash 8)$ or larger, or one of the values in cases 2 and 3. For integers $Lambda_s - r >= n' - 3$. For half-integers $Lambda_s >= n' - 1/2$ and $r <= 7/2$, so $Lambda_s - r >= n' - 4$. All bounds have the form $floor((n' + c) slash 8)$ with a constant $c$, so (size $- m$) depends only on $t$, and so do the kinds.
]

#thm("Remark 5 (detached element)")[The ground set of $Z$ of size $k$ is the ground set of $D$ of size $k$ together with $0_L$. So a class of kind $Z$ in case 1, 2 or 4 can also be covered by a lift of a $D$ of size $k$ and one single element, the lift of $0_L$. This is the number $r$ on the side that carries $8x + r$ (with $r = 0$ in case 2).]

= Gluing

A _gluing row_ for a member $(T; a, b)$ of $cal(F)$ and a residue $t$ is a sequence of pieces
$ S_1, S_2, dots, S_K $
where each $S_i$ is a lift of an object of a member of $cal(F)$ (possibly reversed) or a single number, such that for every $m$ with $n' = 8m + t >= 20$:
+ the ground sets of the pieces are exactly the classes of Lemma 4 for $(T, n')$, where a class of kind $Z$ may be replaced as in Remark 5;
+ for each $i < K$ the last element of $S_i$ and the first element of $S_(i+1)$ sum to a cube and, if $T$ has sides, lie on different sides;
+ the first element of $S_1$ and the last element of $S_K$ are the ends $a$ and $b$, in one order or the other.

The ends of the pieces are fixed numbers that do not depend on $m$, so conditions 2 and 3 are finitely many additions.

#thm("Lemma 6 (gluing)")[Let a gluing row for $(T; a, b)$ and $t$ be given, and let $n' = 8m + t$. If for each piece the object used in it exists in the size required, then an object $(T; a, b)$ of size $n'$ exists.]
#proof[Write the pieces one after another. Each element of the ground set occurs exactly once by condition 1 and Lemma 4. Consecutive elements inside a piece are correct by Lemma 3, and at the joints by condition 2. The ends are correct by condition 3; reverse the sequence if necessary.]

#thm("Proposition 7 (computer or hand check)")[For each of the $45$ members of $cal(F)$ and each $t in {0, dots, 7}$ the row in Appendix B is a gluing row.]

The program `check_tables.py` verifies this. It treats every set as arithmetic progressions whose last element is a linear function of $m$, so condition 1 is checked for all $m$ at once, not for samples.

*Example (kind $A$, ends $10$ and $80$, $t = 3$).* The row says: for $n' = 8m + 3$ take
$ underbrace(10 dots 2, 8x plus.minus 2) quad | quad underbrace(25 dots 113, 8x plus.minus 1) quad | quad underbrace(12 dots 124, "4 mod 8") quad | quad underbrace(219 dots 691, 8x plus.minus 3) quad | quad underbrace(640 dots 80, "0 mod 8") . $
The joints are $2 + 25 = 27$, $113 + 12 = 125$, $124 + 219 = 343$ and $691 + 640 = 1331 = 11^3$. The five pieces are lifts of:
#let piece(i) = [member #i]
- $Z$ with ends $0_L, 1_L$, reversed, shift $2$: $8 dot 1 + 2 = 10$ and $8 dot 0 + 2 = 2$;
- $Z$ with ends $3_L, 14_L$, shift $1$: $25$ and $113$;
- $H$ with ends $3/2, 31/2$, shift $0$: $12$ and $124$;
- $Z$ with ends $27_L, 86_L$, shift $3$: $219$ and $691$;
- $A$ with ends $10, 80$, reversed: $640$ and $80$.
For $n' = 8m + 3$ all five have size $m$. Together they contain each of $1, dots, 8m + 3$ once.

= Induction: rows for every $n >= 1000$

#thm("Proposition 8 (base, by computer)")[$P(n)$ holds for every $n$ with $1000 <= n <= 8003$.]

For each of the 45 members and each of the 7004 sizes an explicit path was found by a heuristic search. It is stored as a certificate, and the separate program `check_base.cpp`, which shares no code with the search, rebuilds every path and checks the definition directly: every element once, right sides, cube sums, right ends. Result: #base.paths paths with #base.steps elements in total, no error.

#thm("Theorem 9")[$P(n)$ holds for every $n >= 1000$.]
#proof[Induction on $n$. For $1000 <= n <= 8003$ this is Proposition 8. Let $n >= 8004 = 8 dot 1000 + 4$ and assume $P(k)$ for all $k$ with $1000 <= k < n$. Take a member of $cal(F)$ and its row for $t = n mod 8$ (Proposition 7). By Lemma 4 every object used in the row has size at least $floor((n - 4) slash 8) >= 1000$ and less than $n$, so it exists by the induction hypothesis. By Lemma 6 the member has an object of size $n$. Hence $P(n)$.]

In particular, for every $n >= 1000$ there is a row of $1, dots, n$ that starts with $10$ and ends with $80$ (member 43).

= Lifting and splitting with the factor 64

_Why not the factor $8$._ With the factor $8$ the numbers $1, dots, n$ split into the classes $0, plus.minus 1, plus.minus 2, plus.minus 3, 4$ modulo $8$. An even cube is divisible by $8$, so two numbers of the same parity from different classes never sum to a cube. If every class is one piece, the pieces have to alternate in parity around the circle, which is impossible with three even and two odd classes. Splitting a class as in Remark 5 does not help for $n equiv 0$ and $n equiv 7$ modulo $8$, because then no class has kind $Z$. With the factor $64 = 4^3$ there are $33$ classes, and even numbers from different classes can sum to a cube, for example $2 + 6 = 8$. A single step from size about $n slash 64$ to $n$ is then enough.

As in Lemma 3, if $x + y = k^3$ then $(64x + c) + (64y - c) = (4k)^3$. So an object of kind $C$ or $Z$ can be lifted by $x_L |-> 64x + c$, $y_R |-> 64y - c$, and an object of kind $A$ or $H$ by $x |-> 64x$; consecutive elements still sum to cubes.

#thm("Lemma 10 (splitting)")[Let $n >= 64$. The set ${1, dots, n}$ is the disjoint union of the following $33$ classes, each of which is a lifted ground set.
+ Class $c in {1, dots, 31}$, the numbers $equiv plus.minus c$ modulo $64$: the lift with shift $c$ of the ground set of size $X = floor((n - c) slash 64)$ of kind $Z$ if $floor((n + c) slash 64) = X$, and of kind $C$ otherwise.
+ Class $0$, the multiples of $64$: the lift of the ground set of $A$ of size $floor(n slash 64)$.
+ Class $32$, the numbers $equiv 32$ modulo $64$: the lift of the ground set of $H$ of size $floor((n + 32) slash 64)$.
If $n >= 64031$, all these sizes are at least $1000$.]
#proof[Every integer is congruent modulo $64$ to exactly one of $0, 32, plus.minus 1, dots, plus.minus 31$, so the classes partition ${1, dots, n}$. In class $c$ the numbers $64x + c$ are those with $0 <= x <= X$, and the numbers $64y - c$ are those with $1 <= y <= Y$, where $Y = floor((n + c) slash 64)$. As $0 < 2c < 64$, we have $Y in {X, X + 1}$. For $Y = X$ this is the ground set of $Z$ of size $X$, and for $Y = X + 1$ that of $C$ of size $X$. Class $0$ is clear. In class $32$ the numbers are $64h$ with $h = 1/2, 3/2, dots$ and $h <= n slash 64$, which is the ground set of $H$ of the size given. The smallest size is at least $floor((n - 31) slash 64)$, which is at least $1000$ for $n >= 64031$.]

= Circles for every $n >= 1000$

Write $n = 64m + u$ with $0 <= u <= 63$. The kind that Lemma 10 gives for class $c$ depends only on $u$: it is $Z$ if $c <= u < 64 - c$ and $C$ otherwise. A _cyclic row_ for $u$ is a cyclic sequence of $33$ pieces $S_1, dots, S_33$, one for each class, such that
+ the piece for a class is the lift of an object of a member of $cal(F)$ (possibly reversed) whose kind is the kind of that class;
+ for each $i$ the last element of $S_i$ and the first element of $S_(i+1)$ sum to a cube, where $S_34 = S_1$.
The ends of the pieces do not depend on $m$, so condition 2 consists of $33$ additions.

#thm("Lemma 11 (cyclic gluing)")[Suppose there is a cyclic row for $u$, and let $n = 64m + u >= 64031$. Then $1, dots, n$ can be arranged in a circle with cube neighbour sums.]
#proof[By Lemma 10 all required sizes are at least $1000$, so by Theorem 9 the objects used by the pieces exist. Write the lifted objects one after another around a circle. Every number $1, dots, n$ occurs exactly once by Lemma 10. Neighbours inside a piece sum to a cube because the piece is a lift, and neighbours at the $33$ joints by condition 2.]

#thm("Proposition 12 (computer or hand check)")[For each $u in {0, dots, 63}$ the row in Appendix C is a cyclic row.]

*Example.* The row for $u = 32$ begins $640 dots 5120 | 5528 dots 1752 | 992 dots 96 | dots.c$ and ends with $89$. The first piece is the lift of member 43 (kind $A$, ends $10, 80$): $64 dot 10 = 640$ and $64 dot 80 = 5120$. The second is the reversed lift of member 27 (kind $Z$, ends $27, 86$) with shift $24$: $64 dot 86 + 24 = 5528$ and $64 dot 27 + 24 = 1752$. The joints are $5120 + 5528 = 22^3$ and $1752 + 992 = 14^3$, and the circle closes with $89 + 640 = 9^3$.

#thm("Theorem 13")[For every $n >= 64031$ the numbers $1, dots, n$ can be arranged in a circle with cube neighbour sums.]
#proof[Lemma 11 and Proposition 12.]

#thm("Proposition 14 (computer)")[For every $n$ with $1000 <= n <= 64030$ the numbers $1, dots, n$ can be arranged in a circle with cube neighbour sums.]
One explicit circle for each of these 63,031 sizes was found by a heuristic search. They are stored as the circle for $n = 1000$ and, for each $n$, the circle for $n + 1$ as a rearrangement of a few slices of the circle for $n$ and the new number. A separate program rebuilds each circle and checks it from the definition. Result: 2,049,452,965 sums, no error.

= Sizes below 1000

#thm("Proposition 15 (data of F. Nouvier)")[For every $n$ with $473 <= n <= 999$ the numbers $1, dots, n$ can be arranged in a circle with cube neighbour sums.]
Nouvier published such circles for $473 <= n <= 10000$ in @psg, in the public domain. The $527$ circles used here are copied in `small-n/circles.txt` and were checked again from the definition. A circle for $n = 473$ was already found by G. Resta @puzzle.

#thm("Proposition 16")[For $3 <= n <= 472$ there is no circle.]
#proof[In a circle of $n >= 3$ numbers every number $x$ has two different neighbours, and they are of the form $k^3 - x$. The following number $x$ has at most one possible neighbour in ${1, dots, n}$ different from $x$.
#align(center, table(columns: 7, align: center, stroke: .4pt, inset: 5pt,
  [$n$], [3–25], [26–59], [60–183], [184–234], [235–295], [296–472],
  [$x$], [1], [4], [32], [108], [216], [256],
  [smallest possible neighbour], [7], [23], [93], [17], [127], [87],
  [next possible neighbour], [26], [60], [184], [235], [296], [473],
))
For example, for $x = 256$ the cubes above $256$ give $343 - 256 = 87$, then $512 - 256 = 256$, which is $x$ itself, and then $729 - 256 = 473$.]

*Proof of Theorem 1.* Theorem 13 and Propositions 14, 15 and 16. $square$

#thm("Proposition 17 (computer)")[Let $2 <= n <= 472$. The numbers $1, dots, n$ can be arranged in a row with cube neighbour sums if and only if $n = 305$, $n = 333$ or $n >= 385$.]
The $90$ rows are listed in `small-n/rows.txt` and were checked from the definition. For $n = 305$ a row was already found by G. Resta @puzzle. For the other $381$ sizes there is no row:
- For $2 <= n <= 294$ and $344 <= n <= 384$ some number has no possible neighbour, or more than two numbers have at most one. This is impossible in a row, where only the two ends have a single neighbour.
- For $295 <= n <= 304$, $306 <= n <= 332$ and $334 <= n <= 343$ there is a _cut_: a set $S$ of numbers such that the other numbers fall into at least $|S| + 2$ classes, with no possible neighbours in different classes. If the numbers of $S$ are removed from a row, at most $|S| + 1$ pieces remain, and each piece lies in one class. This is a contradiction. For example, for $n = 300$ there is such a set with $|S| = 88$ that leaves $90$ classes. One cut is enough for $45$ of the $47$ sizes. For $n = 303$ and $n = 335$ cases are distinguished first: for a number $v$ and two possible neighbours $a, b$, in every row $v$ is not next to $a$, or not next to $b$, or next to no number except $a$ and $b$. Then $5$ and $7$ cuts are enough. The $57$ cuts are listed in `lean/CubeRow/NoRowData.lean`.

As a second check, an exhaustive search (`small-n/search_rows.cpp`, at most $442$ nodes for each size) and a general constraint solver give the same answer for all $137$ sizes from $295$ to $343$ and from $385$ to $472$.

*Proof of Theorem 2.* For $n >= 473$ cut a circle of Theorem 1 at any place. For $n <= 472$ this is Proposition 17. $square$

= Computer checks and how to repeat them

#table(columns: (auto, 1fr), stroke: .4pt, inset: 5pt,
  [`python3 check_tables.py`], [Proposition 7: all 360 rows, for all $m$.],
  [`check_base data/family.txt data/base 1000 8003`], [Proposition 8: all #base.paths paths.],
  [`python3 circles/check_circle_rows.py`], [Proposition 12: all 64 cyclic rows, for all $m$.],
  [`check_circles lean/cert`], [Proposition 14: all 63,031 circles.],
  [`python3 small-n/check_small.py`], [Propositions 15 and 16, and the rows of Proposition 17.],
  [`python3 small-n/check_cuts.py`], [Proposition 17: the cuts.],
  [`search_rows 2 472`], [Second check of Proposition 17 by exhaustive search.],
  [`python3 build.py N ...`], [End-to-end test, not needed for the proof: builds a row of $1, dots, N$ and checks it.],
)
Each check takes less than a minute. The programs that searched for the family, the rows and the base cases are not part of the proof.

A second pair of checkers for Propositions 7 and 8, in the folder `second-check`, was written separately from the first pair. Both report no error on the same data. `check_tables2.py` compares the sets element by element for $m = 12, 13, 40$; this suffices for condition 1, because the last element of every class and of every lifted set is linear in $m$ with the same slope $8$.

*Lean.* The folder `lean` contains proofs of Theorems 1 and 2 in Lean 4, without Mathlib and without extra hypotheses. It includes all explicit paths and circles; the Lean kernel evaluates the checks. There is no `sorry` and no `native_decide`. The only axioms used are `propext`, `Classical.choice` and `Quot.sound`. The statements are:

#block(inset: (left: 1em))[
```lean
theorem CubeRow.cube_circle_iff (n : Nat) (hn : 1 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i < l.length),
        ∃ k, l[i] + l[(i + 1) % l.length] = k ^ 3) ↔ 473 ≤ n

theorem CubeRow.cube_row_iff (n : Nat) (hn : 2 ≤ n) :
    (∃ l : List Nat, l.Perm (List.range' 1 n) ∧
      ∀ (i : Nat) (h : i + 1 < l.length),
        ∃ k, l[i] + l[i + 1] = k ^ 3) ↔ n = 305 ∨ n = 333 ∨ 385 ≤ n
```
]
Here `List.range' 1 n` is the list $1, 2, dots, n$, and the index `(i + 1) % l.length` makes the list a circle. The proof that this index is in range is left out in the display. (For $n = 1, 2$ this formal statement asks whether $1 + 1$ or $1 + 2$ is a cube.) The folder also contains the statement that for $n >= 1000$ there is a row from $10$ to $80$.

= Relation to earlier work

- _Squares._ R. Gerbicz proved in 2018 that $1, dots, n$ can be arranged in a row with square neighbour sums for every $n >= 25$, and in a circle for every $n >= 32$ @gerbicz. We rely on @pc and @jan for the description of his proof. It multiplies a path by $49$, takes shifted copies and joins them. The proof here has the same outline: multiply, shift, join, use induction.
- _Triangular and pentagonal numbers._ V. Jandhyala @jan adapted this scheme and settled the questions of Berlekamp and Guy on rows and circles with triangular and generalized pentagonal neighbour sums. In a closing remark he considers cubes with the factor $27$. He shows that the joining fails if all ends are at most $13$, proposes to give each block a short list of possible ends, and says that a complete proof needs such a list that reproduces itself, together with a base of rows. He leaves this open. The family $cal(F)$ is a self-reproducing list of this type, for the factor $8$.
- _Cubes, single values._ A. Sahay found a row for $n = 386$. G. Resta found the row for $n = 305$ and the circle for $n = 473$, and believed that both are minimal @puzzle. F. Nouvier published circles for every $n$ from $473$ to $10000$, reported that no circle exists for $n < 473$, and conjectured circles for every $n >= 473$ @psg.
- _Cubes, all large $n$._ In a research note @pc (version of 23 October 2026) Nouvier studies how Gerbicz's proof could be carried over to cubes, with the factors $125$ and $1331$. It says that nothing in it is a result yet. With the factor $125$, at most $220$ of the $252$ joining problems were solved. With $1331$ all $2664$ were solved in a simplified model, and the note estimates about $5 dot 10^11$ numbers in the base cases.

What is different here:
+ _The factor $8$ for rows._ Since $4 equiv -4$ modulo $8$, the class of $4$ cannot be split between two copies. It is covered by chains of half-integers instead (kinds $H$, $B$, $U$).
+ _Two-sided objects._ In the kinds with sides each number occurs once on each side (apart from $0$ and the largest number in some kinds), so one object supplies both $8x + r$ and $8x - r$. No sign condition between two different paths is needed.
+ _The factor $64$ for circles._ Circles are closed in one step from the row family; no induction on circles is needed.
+ _The size of the base._ The base cases have about $4.8 dot 10^9$ numbers in total, few enough for the Lean kernel.

= What is not claimed

- _Novelty._ We searched and found no earlier proof of Theorem 1 or Theorem 2. The search was not exhaustive; the mersenneforum thread @gerbicz could not be opened, and MathSciNet and zbMATH were not searched.
- _Peer review._ Nobody outside this project has reviewed the proof.

#set text(9pt)
#set par(spacing: .75em)
#bibliography("refs.yml", title: "References", style: "ieee")

#pagebreak()
#heading(numbering: none)[Appendix A. The family $cal(F)$]
Number, kind and ends.
#set text(9pt)
#columns(5)[
#for f in data.fam [#f.at(0): $#f.at(1)$ #h(.3em) #f.at(2), #f.at(3) \ ]
]
#v(1em)
#set text(10.5pt)
#heading(numbering: none)[Appendix B. The gluing rows]
Each line belongs to a member of $cal(F)$ and a residue $t = n' mod 8$. A piece "$u$ ⟨$j$⟩ $v$" is a lift of member $j$, running from $u$ to $v$. The size of the object is $m$, or $m - 1$ for ⟨$j$−⟩, or $m + 1$ for ⟨$j$+⟩, where $n' = 8m + t$. A superscript ʳ means that member $j$ is used in reverse. A number standing alone is a detached element (Remark 5). "|$k$|" is a joint: the numbers left and right of it sum to $k^3$. The shift and the first side can be read off from the ends: an end $a_L$ of member $j$ goes to $8a + q$.
#v(.5em)
#set text(6.9pt)
#set par(justify: false, leading: .45em)
#let cur = state("c", -1)
#for r in data.rows [
  #if r.at(2) == 0 [#v(.35em)#text(8pt, weight: "bold")[Member #r.at(0): #data.fam.at(r.at(0)).at(1) with ends #data.fam.at(r.at(0)).at(2), #data.fam.at(r.at(0)).at(3)]\ ]
  *#r.at(2):* #h(.3em) #for x in r.at(3) { if type(x) == str [ #text(fill: rgb("#a33"))[|#x|] ] else if x.at(2) == none [#x.at(0)] else [#x.at(0)#text(fill: rgb("#357"))[⟨#x.at(2)⟩]#x.at(1)] } \
]

#pagebreak()
#set text(10.5pt)
#set par(justify: true, leading: .65em)
#heading(numbering: none)[Appendix C. The 64 cyclic rows]
The line $u$ is for $n = 64m + u$. A piece "$p$ ⟨$j$⟩ $q$" is a lift of member $j$ of $cal(F)$ that runs from $p$ to $q$. "|$k$|" is a joint: the numbers left and right of it sum to $k^3$. The last joint closes the circle. The class $c$ of a piece is the distance from $p$ to the nearest multiple of $64$, and the member is reversed if $p$ comes from its second end.
#v(.5em)
#set text(6.9pt)
#set par(justify: false, leading: .45em)
#for (u, row) in circ.enumerate() [
  *#u:* #h(.3em) #for x in row [#x.at(0)#text(fill: rgb("#357"))[⟨#x.at(1)⟩]#x.at(2) #text(fill: rgb("#a33"))[|#x.at(3)|] ] \
]

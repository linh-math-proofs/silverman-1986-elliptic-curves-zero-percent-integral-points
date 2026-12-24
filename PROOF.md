# Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/silverman-1986-elliptic-curves-zero-percent-integral-points>
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25552531>
- **Palomar Registry (Lean-verified):** [PALOMAR-2026-12-24-000253](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1)
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
\title[Integral points on elliptic curves ordered by height]{Elliptic curves of bounded height with an integral point: a three-term asymptotic with period constants}
\author{Linh V. H. Le}
\address{Unaffiliated, USA}
\email{vhlinhle@gmail.com}
\date{\today}
\subjclass[2020]{11G05 (primary); 11D25, 11D45, 11L07}
\keywords{integral points, elliptic curves, arithmetic statistics, real period, exponential sums, binary quartic forms}

## Abstract

Silverman's 1986 textbook records the expectation that almost no elliptic curve $y^2 = x^3 + Ax + B$ over $\Q$ has an integral point. Among the $4X^{5/6} + O(X^{1/2})$ curves with $\abs{A} \le X^{1/3}$ and $\abs{B} \le X^{1/2}$, and assuming a sharp height inequality of Alpöge for the roots of integral quartics, we prove that the number with an integral point is
$\cS X^{3/4} - c_2^*X^{2/3}\log X + c_3^*X^{2/3} + O(X^{2/3 - 1/432})$.
Here $\cS$ is half the integral of the real period over $(a,b) \in [-1,1]^2$, $c_2^* > 0$ is a multiple of the mean square of the real period, and $c_3^*$ is given by an explicit integral formula involving a logarithmic energy of real points. The lower terms come from pairs and collinear triples of small points, counted by a chord parametrization and an exponential-sum bound near the diagonal; large points are handled by $2$-descent and skewed reduction of binary quartic forms.

## Introduction

By Siegel's theorem an elliptic curve $E_{A,B} : y^2 = x^3 + Ax + B$ with $A, B \in \Z$ and $4A^3 + 27B^2 \ne 0$ has finitely many integral points, and one expects almost all such curves to have none. This expectation goes back at least to the first edition of Silverman's *Arithmetic of Elliptic Curves* \cite[p.~269]{Sil86}, as Alpöge points out in \cite{Alp14}. Alpöge proved that the average number of integral points is bounded when the curves are ordered by height \cite{Alp14}, and Alpöge and Ho bounded the second moment \cite{AH18}. In \cite[Theorem~D]{Le26} we showed, assuming the same height inequality (Hypothesis~H below), that the number of curves of height at most $X$ with an integral point is of exact order $X^{3/4}$; only the lower bound there is unconditional. Here we determine this number up to a power-saving error.

For real $X \ge 1$ put
\begin{align*}
  \cE(X) &:= \bigl\{(A,B) \in \Z^2 : 4A^3 + 27B^2 \ne 0,\ \abs{A} \le X^{1/3},\ \abs{B} \le X^{1/2}\bigr\},\\
  \Eint(X) &:= \bigl\{(A,B) \in \cE(X) : y^2 = x^3 + Ax + B \text{ for some } (x,y) \in \Z^2\bigr\}.
\end{align*}
The singular pairs in the box are $(-3m^2, \pm 2m^3)$, so $\#\cE(X) = 4X^{5/6} + O(X^{1/2})$.

### The constants

Write $w_+ := \max(w,0)$. For $(a,b) \in [-1,1]^2$ with $4a^3 + 27b^2 \ne 0$, the real period of $E_{a,b} : v^2 = u^3 + au + b$ is $\Omega_\R(E_{a,b}) = \int_{E_{a,b}(\R)}\abs{du/2v} = \int_{u^3 + au + b > 0}(u^3 + au + b)^{-1/2}\,du$. Put
\begin{equation}
\begin{aligned}
  \cS &:= \frac12\int_{-1}^{1}\!\!\int_{-1}^{1}\Omega_\R(E_{a,b})\,da\,db \\
  &\phantom{:}= \int_{-1}^{1}\!\!\int_{-\infty}^{\infty}\Bigl(\sqrt{(u^3 + au + 1)_+} - \sqrt{(u^3 + au - 1)_+}\Bigr)\,du\,da,
\end{aligned}
\end{equation}
where the two expressions agree by Tonelli's theorem, since $\int_{-1}^{1}\frac12(t + b)_+^{-1/2}\,db = \sqrt{(t+1)_+} - \sqrt{(t-1)_+}$. For $u_1 < u_2$ and $\alpha_i := u_i^3 + au_i$, let
\begin{equation}
  W(u_1,u_2) := \int_{-1}^{1}\!\!\int_{-1}^{1}\frac{\mathbf 1_{b > -\alpha_1}\mathbf 1_{b > -\alpha_2}}{\sqrt{(b + \alpha_1)(b + \alpha_2)}}\,db\,da,
\end{equation}
and define
\begin{equation}
  c_2^* := \frac{1}{8\pi^2}\int_{-1}^{1}\!\!\int_{-1}^{1}\Omega_\R(E_{a,b})^2\,da\,db = \frac{1}{4\pi^2}\iint_{u_1 < u_2}W(u_1,u_2)\,du_1\,du_2,
\end{equation}
\begin{equation}
\begin{gathered}
  \ccol := \frac{2\pi^2}{3}c_2^*, \qquad c_{2,0} := 6\Bigl(2\gamma - \frac{\zeta'(2)}{\zeta(2)} - \frac{\log 2}{3}\Bigr)c_2^* + \frac{3}{2\pi^2}I_{\log}, \qquad c_3^* := \ccol - c_{2,0},\\
  I_{\log} := \iint_{u_1 < u_2}W(u_1,u_2)\log(u_2 - u_1)\,du_1\,du_2,
\end{gathered}
\end{equation}
where $\gamma$ is Euler's constant. Since a point of $E_{a,b}(\R)$ with $v > 0$ and its reflection carry the same $u$, $I_{\log}$ is half the integral over $(a,b) \in [-1,1]^2$ of the logarithmic energy $\iint\log\abs{u(P_1) - u(P_2)}\,\abs{\omega(P_1)}\,\abs{\omega(P_2)}$ of the real Néron measure. Numerically $\cS = 7.961\ldots$, $c_2^* = 0.8929\ldots$ and $c_3^* = -7.6337\ldots$.

### The height input

For a point $P$ of projective space over a number field, $h(P)$ denotes its absolute logarithmic Weil height, and $\rad n$ is the product of the primes dividing $n$.

\begin{hypothesis}
For every $\varepsilon > 0$ there is $c(\varepsilon)$ such that the following holds. Let $f \in \Z[T]$ be monic and irreducible of degree $4$, with discriminant $D \ne 0$ and roots $\alpha_1, \dots, \alpha_4$ in a splitting field. Then the point $\alpha^\Delta := (\alpha_i - \alpha_j)_{i \ne j}$ satisfies
\[
  h(\alpha^\Delta) \le (1 + \varepsilon)\log\rad\abs{D} + c(\varepsilon).
\]
\end{hypothesis}

Hypothesis~H is the case of degree $4$ over $\Q$ of the sharp height bound for points of the projective line with good reduction outside a finite set of primes. This bound belongs to the effective Mordell-type theorems announced and formally proved by Alpöge et al.\ \cite{Alp26}, with $c(\varepsilon)$ explicit of Ackermann size.

**Theorem.** 
Assume Hypothesis~H. Then $\cS, c_2^* \in (0,\infty)$, $c_3^* \in \R$, and for all $X \ge 2$,
\begin{equation}
  \#\Eint(X) = \cS X^{3/4} - c_2^*X^{2/3}\log X + c_3^*X^{2/3} + O\bigl(X^{2/3 - 1/432}\bigr).
\end{equation}
Consequently
\begin{equation}
  \frac{\#\Eint(X)}{\#\cE(X)} = \frac{\cS}{4}X^{-1/12} - \frac{c_2^*}{4}X^{-1/6}\log X + \frac{c_3^*}{4}X^{-1/6} + O\bigl(X^{-1/6 - 1/432}\bigr),
\end{equation}
$\#\Eint(X) < \cS X^{3/4}$ for all sufficiently large $X$, and there is an absolute constant $C$ with $\#\Eint(X) \le CX^{3/4}$ for all $X \ge 1$.

The uniform bound $\#\Eint(X) \le CX^{3/4}$ needs only Sections~(sec:first) and~(sec:deep). The second and third terms need Sections~(sec:deficit)--(sec:triples).

### Architecture

Fix $\beta := 1/150$, $W_1 := X^{1/3 + \beta}$, $R := 8X^{1/210}$ and $U_0 := RX^{1/6}$. The scale $X^{1/6}$ is where integral points are typical, and $U_0$ sits just above it. The overcount is moved down to $U_0$ because the chord lattice counts of Section~(sec:pairs) have errors growing with $R$, so they are accurate only near scale $X^{1/6}$. Truncating pairs and triples at $U_0$ loses $R^{-1/2}X^{2/3}$, while raising $R$ is limited by the lattice errors $R^{7/2}X^{7/12}$ and, more severely, by the non-collinear bound $R^{31/8}X^{31/48}$. Equating $R^{-1/2}X^{2/3} = R^{31/8}X^{31/48}$ gives $R^{35/8} = X^{1/48}$, so $R \asymp X^{1/210}$ and a saving of $X^{-1/420}$; the exponent $\delta_0 = 1/432$ absorbs the $\varepsilon$- and logarithmic losses. Write $k_+(A,B;W)$ for the number of integral points $(x,y)$ on $E_{A,B}$ with $\abs{x} \le W$ and $y > 0$, and set
\begin{equation}
  S_+(X;W) := \sum_{(A,B) \in \cE(X)}k_+(A,B;W), \qquad M_+(X;W) := \sum_{(A,B) \in \cE(X)}\binom{k_+(A,B;W)}{2}.
\end{equation}
Let $\Eint^{\le W}(X)$ be the set of curves with an integral point with $\abs{x} \le W$. If such a curve has no rational $2$-torsion, then it has a point with $\abs{x} \le W$ and $y > 0$, so it contributes at least $1$ to $S_+(X;W)$. The proof has three layers, shown below.
\begin{center}
\begin{tikzpicture}[x=1cm,y=1cm,font=\small]
  \draw[->] (0,0)--(12.2,0) node[right]{$x$};
  \foreach \p/\l in {0.2/{$-2X^{1/6}$},3.0/{$U_0$},6.4/{$W_1$},9.0/{$X^{1/2}$}} {\draw (\p,0.12)--(\p,-0.12) node[below]{\l};}
  \draw[fill=blue!10] (0.2,0.25) rectangle (3.0,1.45); \node[align=center] at (1.6,0.85) {pairs, triples\\$c_2^*,\,c_3^*$};
  \draw[fill=blue!5] (3.0,0.25) rectangle (6.4,1.45); \node[align=center,font=\footnotesize] at (4.7,0.85) {deficit transfer;\\pinch window\\near $X^{1/3}$};
  \draw[decorate,decoration={brace,amplitude=5pt}] (0.2,1.55) -- (6.4,1.55) node[midway,above=5pt]{first moment: $\cS X^{3/4}$};
  \draw[fill=green!10] (6.4,0.25) rectangle (9.0,1.45); \node[align=center] at (7.7,0.85) {crude count};
  \draw[fill=red!10] (9.0,0.25) rectangle (12.0,1.45); \node[align=center] at (10.5,0.85) {descent,\\height cap};
\end{tikzpicture}
\end{center}
First, a lattice-point count evaluates $S_+(X;W_1) = \cS X^{3/4} + O(X^{2/3 - \beta/2})$ (Proposition~(prop:first)).

Second, the overcount $S_+(X;W_1) - \#\Eint^{\le W_1}(X)$, which comes from curves with several small points, is reduced to $W = U_0$ at a cost bounded by the pairs with one point beyond $U_0$ (Lemma~(lem:deficit) and Proposition~(prop:pinch)). At $W = U_0$, inclusion--exclusion compares it with the number of pairs minus the number of collinear triples (Lemma~(lem:bridge)). The pairs $M_+(X;U_0)$ give $c_2^*X^{2/3}\log X + c_{2,0}X^{2/3}$ (Proposition~(prop:pairs)), the collinear triples give $\ccol X^{2/3}$ (Proposition~(prop:col)), and the remaining triples are smaller (Proposition~(prop:noncol)). The logarithm in the second term has an arithmetic source. Two integral points at distance $k$ are correlated through the chord factorization $d_1d_2 = k(S(x_1,x_2) + A)$ of (eq:chord). The splittings $k = qg$ weight each $k$ by $\sigma_*(k)$, whose mean grows like $\frac{3}{\pi^2}\log k$ (Lemma~(lem:hyperbola)), and summing up to $k \asymp h^{-1} = X^{1/6}$ produces the factor $\log(1/h) = \frac16\log X$.

Third, the curves whose integral points all exceed $W_1$ in abscissa are of lower order. Abscissae up to $X^{1/2}$ are counted crudely (Lemma~(lem:mid)). Beyond $X^{1/2}$ we take the point $(x_*,y_*)$ of least abscissa. Its $2$-descent quartic is irreducible off two thin sets (Proposition~(prop:descent)), and has invariant height scale $H_0 \asymp \max(\abs{A}^{1/2}, \abs{B}^{1/3}) \ll X^{1/6}$. A skewed $\GL_2(\Z)$-reduction makes it represent $1$ at a primitive vector of skewed size $\Usk$ with $x_* \ll H_0^2\Usk^4$ (Proposition~(prop:reduce)). Hypothesis~H caps $\Usk \ll X^{11/24 + \varepsilon}$ (Proposition~(prop:cap)), and a dyadic count gives $O(X^{5/8 + \varepsilon})$ (Proposition~(prop:deep)).

The cutoff $X^{1/2}$ between the crude count and the descent balances two terms. For a cutoff $V_{\max}$, Lemma~(lem:mid) below $V_{\max}$ costs $X^{1/3}V_{\max}^{1/2}$, while the small-$\Usk$ regime of Proposition~(prop:deep) costs $H_0^5V_{\max}^{-1/2} \ll X^{5/6}V_{\max}^{-1/2}$ when every point exceeds $V_{\max}$. These agree at $V_{\max} = X^{1/2}$, where both equal $X^{7/12}$. The same threshold makes the descent argument work, since it needs $x_* > 6X^{1/3}$.

### Conventions

Implied constants are absolute unless subscripted. Throughout Sections~(sec:prelim)--(sec:deep) we assume $X \ge 10^{36}$; for smaller $X$ every statement of Theorem~(thm:main) is trivial. We write $\tau(n)$ for the number of divisors, $A_X := \lfloor X^{1/3}\rfloor$, $B_X := \lfloor X^{1/2}\rfloor$, $h := X^{-1/6}$, $S(x_1,x_2) := x_1^2 + x_1x_2 + x_2^2$, and
\[
  \cT_2(X) := \{(A,B) \in \cE(X) : x^3 + Ax + B \text{ has a rational root}\}.
\]

## Preliminaries

**Lemma.** 
Let $\abs{A} \le X^{1/3}$ and $\abs{B} \le X^{1/2}$. Every real point of $y^2 = x^3 + Ax + B$ has $x > -2X^{1/6}$, and every real root of $x^3 + Ax + B$ has absolute value less than $2X^{1/6}$. Moreover $\#\cT_2(X) = O(X^{1/2})$.

**Proof.** 
If $t := \abs{x} \ge 2X^{1/6}$, then $t^3 - \abs{A}t - \abs{B} \ge t(t^2 - X^{1/3}) - X^{1/2} \ge 5X^{1/2} > 0$. A rational root of the monic cubic is an integer $x_0$ with $\abs{x_0} < 2X^{1/6}$, and each of the $O(X^{1/2})$ pairs $(x_0,A)$ fixes $B$.

**Lemma.** 

  
-  The function $\Phi(u) := \int_{-1}^{1}\bigl(\sqrt{(u^3 + au + 1)_+} - \sqrt{(u^3 + au - 1)_+}\bigr)\,da$ vanishes on $(-\infty,-2]$, satisfies $\Phi(u) \le 4u^{-3/2}$ on $[2,\infty)$, where it decreases, and lies in $C^1(\R)$. In particular $\Var_\R\Phi < \infty$ and $\int_\R\Phi = \cS \in (0,\infty)$.
  
-  For $u_1 < u_2$, $W(u_1,u_2) = 0$ if $u_1 \le -2$, $W \ge 6/13$ on $-\frac12 \le u_1 < u_2 \le \frac12$, and for $-2 < u_1 < u_2$,
  \begin{equation}
    W(u_1,u_2) \le
    \begin{cases}
      10 + 2\log_+\bigl(1/(u_2 - u_1)\bigr) & \text{if } u_2 < 2,\\
      80(1 + \abs{u_1})^{-3/2}(1 + u_2)^{-3/2} & \text{if } u_2 \ge 2.
    \end{cases}
  \end{equation}
  Hence $W$ and $W\abs{\log(u_2 - u_1)}$ are integrable, both identities in (eq:c2) hold, $c_2^* \in (0,\infty)$, and $I_{\log} \in \R$.

**Proof.** 
(lem:const-phi) For $u \le -2$ and $\abs{a} \le 1$, $u^3 + au + 1 \le -5$. For $u \ge 2$,
\[
  \sqrt{u^3 + au + 1} - \sqrt{u^3 + au - 1} = \frac{2}{\sqrt{u^3 + au + 1} + \sqrt{u^3 + au - 1}} \le 2u^{-3/2},
\]
and the integrand decreases in $u$ because $3u^2 + a > 0$. For $u \ne 0$, integrating in $a$ gives
\[
  \Phi(u) = \frac{2}{3\abs{u}}\sum_{\sigma_1,\sigma_2 \in \{\pm1\}}\sigma_1\sigma_2\bigl(u^3 + \sigma_1 + \sigma_2\abs{u}\bigr)_+^{3/2},
\]
which is $C^1$ on $u \ne 0$ because $t \mapsto t_+^{3/2}$ is $C^1$. For $\abs{u} \le \frac12$ we have $u^3 + au + 1 > 0 > u^3 + au - 1$ for all $a$, so $\Phi(u) = \int_{-1}^{1}\sqrt{u^3 + au + 1}\,da$ is smooth near $0$. A $C^1$ function on $[-2,2]$ has bounded variation, and with the monotone tail this gives $\Var_\R\Phi < \infty$. The integral identity is (eq:csilv), and $\cS > 0$ because the integrand is at least $\sqrt{3/8}$ on $[-\frac12,\frac12]^2$.

(lem:const-W) Fix $a$. If $\min(\alpha_1,\alpha_2) \le -1$, the inner integral vanishes. Otherwise, with $b_{\min} := \max(-1, -\alpha_1, -\alpha_2)$, integrating $\frac{d}{db}2\log(\sqrt{b + \alpha_1} + \sqrt{b + \alpha_2}) = ((b + \alpha_1)(b + \alpha_2))^{-1/2}$ gives
\begin{equation}
  W(u_1,u_2) = 2\int_{-1}^{1}\mathbf 1_{\min(\alpha_1,\alpha_2) > -1}\log\frac{\sqrt{\alpha_1 + 1} + \sqrt{\alpha_2 + 1}}{\sqrt{b_{\min} + \alpha_1} + \sqrt{b_{\min} + \alpha_2}}\,da.
\end{equation}
For $u_1 \le -2$, $\alpha_1 \le -6$. On $[-\frac12,\frac12]^2$, $0 < b + \alpha_i \le \frac{13}{8}$ for $b \in (\frac58,1]$, so $W \ge 2\cdot\frac38\cdot\frac{8}{13}$. If $u_2 \ge 2$, then $b + \alpha_2 > \frac12u_2^3$, so $W \le 2\sqrt2u_2^{-3/2}\Phi(u_1)$, and $\Phi(u) \le 15(1 + \abs u)^{-3/2}$ gives the second case. If $-2 < u_1 < u_2 < 2$, put $w := u_2 - u_1$. The numerator in (eq:Wlog) is at most $2\sqrt{11} < 7$, and the denominator is at least $\sqrt{\abs{\alpha_2 - \alpha_1}} = \sqrt{w\abs{S(u_1,u_2) + a}}$. Since $\int_{-1}^{1}\log_+\abs{S + a}^{-1}\,da \le 2$, we get $W < 10 + 2\log_+(1/w)$. Integrability follows from (eq:Wbound). The second identity in (eq:c2) follows from Tonelli's theorem, because each $u$ with $u^3 + au + b > 0$ lifts to two real points carrying $\abs{du/2v}$, and $W$ is symmetric.

We use the following elementary divisor-sum bounds, valid for real $K, \lambda \ge 1$. Each follows by writing $k = qg$ and summing over one variable:
\begin{equation}
\begin{gathered}
  \sum_{k \le K}\tau(k) \le K(1 + \log K), \qquad \sum_{k \le K}\sum_{g \mid k}\frac1g \le 2K, \qquad \sum_{k \le K}\sum_{g \mid k}g \le 2K^2,\\
  \sum_{k \le K}\sum_{\substack{g \mid k\\ g \ge \lambda\sqrt k}}\frac1g \le \frac{3\sqrt K}{\lambda}, \qquad \sum_{k \le K}\sum_{\substack{g \mid k\\ g \le \lambda^{-1}\sqrt k}}g \le \frac{K^{3/2}}{\lambda}, \qquad \sum_{k \le K}\frac{\tau(k)}{k^{\alpha}} \ll_\alpha K^{1-\alpha}\log(2K)
\end{gathered}
\end{equation}
for $\alpha \in [0,1)$, and also $\sum_{k \le K}\tau(k)/k \le (1 + \log K)^2$, $\sum_{k > K}\tau(k)k^{-3/2} \ll K^{-1/2}\log(2K)$, and $\tau(m) \ll_\eta m^\eta$. Finally, for a function $f$ of bounded variation and integers $a \le b$,
\begin{equation}
\begin{gathered}
  \Bigl|\sum_{n=a}^{b}f(n) - \int_{a - 1/2}^{b + 1/2}f\Bigr| \le \Var_{[a - 1/2, b + 1/2]}f,\\
  \Bigl|\sum_{n=a}^{b}f(n) - \int_{a-1}^{b}f\Bigr| \le \Var_{[a-1,b]}f,
\end{gathered}
\end{equation}
and $\Var$ is subadditive under $f \pm g$, $\max$, $\min$ and $f \mapsto f_+$.

## The first moment and the intermediate range

**Lemma.** 
The number of $(A,B) \in \cE(X)$ such that $E_{A,B}$ has an integral point with $W_1 < \abs{x} \le X^{1/2}$ is $O(X^{2/3 - \beta/2} + X^{7/12})$.

**Proof.** 
By Lemma~(lem:basic) such a point has $x > W_1$. Cover $(W_1, X^{1/2}]$ by $O(\log X)$ dyadic intervals $[V,2V)$. Fix an integer $x \in [V,2V)$. Then $\abs{Ax + B} < 2X^{1/3}x < \frac12x^3$, so we may take $y > 0$, and $\abs{y - x^{3/2}} = \abs{Ax + B}/(y + x^{3/2}) < 2X^{1/3}V^{-1/2}$. This leaves at most $4X^{1/3}V^{-1/2} + 1$ values of $y$. Given $(x,y)$, $A$ lies in an interval of length $2X^{1/2}/x$ and fixes $B$. The count over $[V,2V)$ is therefore
\[
  \ll X^{5/6}V^{-1/2} + X^{1/3}V^{1/2} + X^{1/2} + V,
\]
and summing over $V$ gives $O(X^{5/6}W_1^{-1/2} + X^{7/12} + X^{1/2}\log X)$, where $X^{5/6}W_1^{-1/2} = X^{2/3 - \beta/2}$.

At scale $V$ the bound of Lemma~(lem:mid) is $X^{5/6}V^{-1/2}$, which is $o(X^{2/3})$, below the third term of (eq:main), only for $V$ of larger order than $X^{1/3}$. So $W_1 = X^{1/3 + \beta}$ sits just past the point where crude counting becomes affordable, and below it we count the first moment exactly. Any $\beta \in (0,1/12]$ keeps the lattice-point errors below inside $O(X^{7/12})$ and gives a power saving $X^{2/3 - \beta/2}$. The value of $\beta$ is fixed later by the pinch window (Proposition~(prop:pinch)).

**Proposition.** 
We have $S_+(X;W_1) = \cS X^{3/4} + O(X^{2/3 - \beta/2} + X^{7/12})$.

**Proof.** 
We count lattice points in planar fibres over $x$.

*Reduction to fibres.* Each of the $O(X^{1/6})$ singular pairs in the box has at most one point with $y > 0$ over each $x$, so re-inserting them costs $O(X^{1/6}W_1) = O(X^{1/2 + \beta})$. By Lemma~(lem:basic),
\[
  S_+(X;W_1) = \sum_{-X_0 \le x \le W_1}N(x) + O(X^{1/2 + \beta}),
\]
where $X_0 := \lfloor 4X^{1/6}\rfloor$ and $N(x) := \#\{(A,y) \in \Z \times \Z_{>0} : \abs A \le A_X,\ \abs{y^2 - x^3 - Ax} \le B_X\}$. The continuous analogue is the area
\begin{equation}
\begin{aligned}
  \Psi(x) &:= \meas\bigl\{(A,y) \in [-X^{1/3},X^{1/3}] \times (0,\infty) : \abs{y^2 - x^3 - Ax} \le X^{1/2}\bigr\}\\
  &\phantom{:}= X^{7/12}\,\Phi(xX^{-1/6}),
\end{aligned}
\end{equation}
by the substitution $(x,A,y) = (X^{1/6}u, X^{1/3}a, X^{1/4}v)$.

*The core $\abs x \le X_0$.* For fixed $x$ and $A$, the admissible $y$ are the positive integers in an interval of length $\psi_{B_X}(x,A)$, where $\psi_\gamma(x,A) := \sqrt{(x^3 + Ax + \gamma)_+} - \sqrt{(x^3 + Ax - \gamma)_+}$. Since $\sqrt s - \sqrt t \le \sqrt{s - t}$, replacing $B_X$ by $X^{1/2}$ changes $\psi$ by less than $2$. Hence $N(x) = \sum_{\abs A \le A_X}\psi_{X^{1/2}}(x,A) + O(X^{1/3})$. As a function of $A$, $\psi_{X^{1/2}}$ is unimodal with values in $[0,\sqrt2X^{1/4}]$, so (eq:V2) replaces the sum by $\Psi(x)$ at cost $O(X^{1/4})$. Over the $O(X^{1/6})$ core values of $x$, the error is $O(X^{1/2})$.

*The outer range $X_0 < x \le W_1$.* With $A$ as the outer variable, the rounding error would be $O(X^{1/3})$ per $x$, which is $O(X^{2/3 + \beta})$ in total. So we fix $y$ and count $A$ instead. For $x > X_0$, the interval $I(x,y)$ of real $A \in [-X^{1/3},X^{1/3}]$ with $\abs{y^2 - x^3 - Ax} \le X^{1/2}$ is nonempty only when $\abs{y^2 - x^3} \le X^{1/3}x + X^{1/2}$. This confines $y$ to an interval of length less than $2X^{1/3}x^{-1/2}$, a quantity that is at least $1$ because $x \le W_1$. So there are $O(X^{1/3}x^{-1/2})$ active $y$.

Each integer count differs from $L(x,y) := \meas I(x,y)$ by $O(1)$. As a function of $y > 0$, $L(x,y)$ is unimodal with maximum $2X^{1/2}/x$, and $\int_0^\infty L(x,y)\,dy = \Psi(x)$. Hence $N(x) = \Psi(x) + O(X^{1/3}x^{-1/2} + X^{1/2}x^{-1})$, and summing over $x \le W_1$ costs $O(X^{1/2 + \beta/2} + X^{1/2}\log X)$.

*The sum over $x$.* By Lemma~(lem:const)(lem:const-phi) and (eq:V2) with spacing $h$,
\[
  \sum_{x = -X_0}^{\lfloor W_1\rfloor}\Phi(xh) = h^{-1}\int_{-\infty}^{T}\Phi + O(1), \qquad T \ge \tfrac12X^{1/6 + \beta}.
\]
The tail beyond $T$ is at most $8T^{-1/2} \ll X^{-1/12 - \beta/2}$. Multiplying by $X^{7/12}$ and collecting the errors (all $O(X^{7/12})$ for $\beta \le 1/12$) proves the claim.

## The deficit above \texorpdfstring{$U_0$
{U0} and the pinch window}

**Lemma.** 
For real $2X^{1/6} \le W_0 \le W$,
\begin{equation}
\begin{aligned}
  0 &\le \bigl(S_+(X;W) - \#\Eint^{\le W}(X)\bigr) - \bigl(S_+(X;W_0) - \#\Eint^{\le W_0}(X)\bigr)\\
  &\le \#\cT_2(X) + M_+(X;W) - M_+(X;W_0),
\end{aligned}
\end{equation}
and $M_+(X;W) - M_+(X;W_0)$ counts the integer tuples $(x_1,y_1,x_2,y_2,A,B)$ with $(A,B) \in \cE(X)$, $-2X^{1/6} < x_1 < x_2 \le W$, $x_2 > W_0$, $y_1, y_2 > 0$, and $y_i^2 = x_i^3 + Ax_i + B$.

**Proof.** 
For integers $k_0, k_1 \ge 0$, a case check ($k_1 = 0$; $k_0 = 0 < k_1$; $k_0, k_1 \ge 1$) gives
\[
  0 \le k_1 - \mathbf 1_{k_0 = 0,\,k_1 \ge 1} \le k_0k_1 + \binom{k_1}{2} = \binom{k_0 + k_1}{2} - \binom{k_0}{2}.
\]
Apply this with $k_0 := k_+(A,B;W_0)$ and $k_1 := k_+(A,B;W) - k_0$. For a curve outside $\cT_2(X)$, membership in $\Eint^{\le W_0}$ and in $\Eint^{\le W}$ is $\mathbf 1_{k_0 \ge 1}$ and $\mathbf 1_{k_0 + k_1 \ge 1}$ respectively. For a curve in $\cT_2(X)$, both memberships hold by Lemma~(lem:basic), and its contribution $k_1$ is at most $1 + \binom{k_0 + k_1}{2} - \binom{k_0}{2}$. Summing over $(A,B)$ proves (eq:deficit).

The pairs with one point beyond $U_0$ are controlled by arithmetic in the chord. For a counted tuple put $k := x_2 - x_1$, $d_1 := y_2 - y_1$, $d_2 := y_2 + y_1$, $g := \gcd(k,d_2)$, $q := k/g$, $m_2 := d_2/g$ and $m_1 := d_1/q$. Subtracting the two curve equations gives
\begin{equation}
  d_1d_2 = k\bigl(S(x_1,x_2) + A\bigr),
\end{equation}
so $q \mid d_1$, and $(x_1,k,d_1,d_2)$ recovers $x_2$, $y_1$, $y_2$, $A = d_1d_2/k - S(x_1,x_2)$ and
\begin{equation}
  B = Q_{x_1,x_2}(d_1,d_2), \qquad Q_{x_1,x_2}(u,v) := \frac{u^2 + v^2}{4} - \frac{x_1 + x_2}{2k}uv + x_1x_2(x_1 + x_2).
\end{equation}
At $(d_1,d_2)$ we have $\partial_uQ = -(x_1y_2 + x_2y_1)/k$ and $\partial_vQ = -(x_1y_2 - x_2y_1)/k$. The difficulty is the *pinch window*, where $x_1 \approx x_2 \approx X^{1/3}$ and $q \approx g \approx \sqrt k$. There the crude fibre bounds lose all savings, so we detect the two integrality conditions on $(m_2,m_1)$ with exponential sums.

**Lemma.** 
Write $e(u) := e^{2\pi iu}$ and $\nrm t$ for the distance from $t$ to $\Z$.

  
-  For every integer $H_* \ge 1$ and $t_1, t_2 \in \R$,
  \[
    \mathbf 1_{\nrm{t_2} \le \frac{1}{2H_*}}\mathbf 1_{\nrm{t_1} \le \frac{1}{2H_*}} \le \frac{\pi^4}{16H_*^2}\sum_{\abs{h_1},\abs{h_2} < H_*}\Bigl(1 - \frac{\abs{h_2}}{H_*}\Bigr)\Bigl(1 - \frac{\abs{h_1}}{H_*}\Bigr)e(h_2t_2 + h_1t_1).
  \]
  
-  \textup{(Kusmin--Landau)} If $f \in C^1([N_1,N_2])$, $f'$ is monotone, and $\lambda \le \pm f' \le 1 - \lambda$ for some $\lambda \in (0,\frac12]$, then $\abs{\sum_{N_1 \le n \le N_2}e(f(n))} \le 2/(\pi\lambda)$.
  
-  \textup{(van der Corput)} If $\phi \in C^2([a,b])$ and $\abs{\phi''} \ge \Lambda_2 > 0$, then
  \[
    \Bigl|\sum_{a \le n \le b}e(\phi(n))\Bigr| \le \frac{4(\abs{\phi'(b) - \phi'(a)} + 2)}{\sqrt{\Lambda_2}} + 1.
  \]

**Proof.** 
(lem:expsum-fejer) The Fejér kernel $F_{H_*}(t) = H_*^{-1}\abs{\sum_{n<H_*}e(nt)}^2$ satisfies $F_{H_*}(t) \ge 4H_*/\pi^2$ when $\nrm t \le 1/(2H_*)$, by $\abs{\sin\pi H_*\tau} \ge 2H_*\abs\tau$ and $\abs{\sin\pi\tau} \le \pi\abs\tau$. Multiply the bounds at $t_1$ and $t_2$. (lem:expsum-kl) This is the standard Abel-summation proof with $c_n = (1 - e(f(n+1) - f(n)))^{-1}$, which gives $1/\sin(\pi\lambda) + \cot(\pi\lambda) = \cot(\pi\lambda/2)$. (lem:expsum-vdc) If $\Lambda_2 \ge \frac14$, count trivially. Otherwise split $[a,b]$ according to whether $\phi'$ lies within $\delta := \sqrt{\Lambda_2}$ of an integer. There are fewer than $L + 2$ pieces of each kind, where $L := \abs{\phi'(b) - \phi'(a)}$. Bad pieces have length at most $2/\sqrt{\Lambda_2}$, and good pieces are bounded by (lem:expsum-kl).

**Proposition.** 
For $R_0 \in [8, X^{1/6}]$,
\begin{equation}
\begin{aligned}
  M_+(X;W_1) - M_+(X;R_0X^{1/6}) &\ll R_0^{-1/2}X^{2/3}\log X + X^{2/3 - \beta/2}(\log X)^2\\
  &\quad + X^{\frac{13}{21} + \frac{16}{3}\beta}(\log X)^4 + X^{5/8}.
\end{aligned}
\end{equation}
At $R_0 = R = 8X^{1/210}$ this is $O(X^{2/3 - 1/420}\log X)$.

The parameter $\beta$ is fixed here. The pinch term $X^{13/21 + 16\beta/3}$ saves a power of $X^{2/3}$ only when $\beta < 1/112$, while the first-moment error $X^{2/3 - \beta/2}$ wants $\beta$ large. The choice $\beta = 1/150$ puts both exponents at most $2/3 - 1/300$; the pinch exponent $13/21 + 8/225$ is strictly smaller.

**Proof.** 
We split into four disjoint regimes. All shells are dyadic, the divisor sums are those of (eq:divsums), and $V_i$ denotes the dyadic scale of $x_i$.

*Step 1: mixed tail, $x_1 \le 4X^{1/6* < R_0X^{1/6} < x_2 \le W_1$.} Take $x_2 \in [V,2V)$, so $k \in [\frac12V, 3V)$, $0 < y_1 < 9X^{1/4}$ and $\abs{y_2 - x_2^{3/2}} < X^{1/4}$. Both $d_1$ and $d_2$ lie within $10X^{1/4}$ of $(x_1 + k)^{3/2}$, and given $(x_1,k)$ and one of them, (eq:chord) confines the other to an interval of length $O(X^{1/3}V^{-1/2})$. At fixed $(k,g)$, choose $(d_2,x_1,d_1)$ when $g \ge \sqrt k$ and $(d_1,x_1,d_2)$ otherwise, and use the congruences $d_2 \in g\Z$, $d_1 \in q\Z$. This gives at most
\begin{gather*}
  \Bigl(\frac{X^{1/6}V^{1/2}}{g} + 1\Bigr)\Bigl(\frac{X^{1/4}}{V^{1/2}} + 1\Bigr)\Bigl(\frac{gX^{1/3}}{V^{3/2}} + 1\Bigr) \qquad (g \ge \sqrt k),\\
  \Bigl(\frac{gX^{1/6}}{V^{1/2}} + 1\Bigr)\Bigl(\frac{X^{1/4}}{V^{1/2}} + 1\Bigr)\Bigl(\frac{X^{1/3}}{gV^{1/2}} + 1\Bigr) \qquad (g < \sqrt k)
\end{gather*}
tuples, up to constants. Summing over $g \mid k$, $k \ll V$ and dyadic $V \ge R_0X^{1/6}$ gives $\ll R_0^{-1/2}X^{2/3}\log X + X^{5/8}$.

*Step 2: non-pinch outer pairs, $4X^{1/6* < x_1 < x_2 \le W_1$, $V_1V_2 \le X^{2/3 - 2\beta}$.} Here $\abs{y_i - x_i^{3/2}} < X^{1/3}V_i^{-1/2}$. So $d_2$ lies within $\Delta_2 := 2X^{1/3}V_1^{-1/2}$ of $D_0(x_1,k) := x_1^{3/2} + (x_1 + k)^{3/2}$, and $d_1$ lies within $8kX^{1/3}V_1^{-1/2}V_2^{-1}$ of $F_0(x_1,k) := (x_1 + k)^{3/2} - x_1^{3/2}$. The derivatives $\partial_uQ$ and $\partial_vQ$ have sizes $\gg V_1V_2^{3/2}/k$ and $\gg V_1V_2^{1/2}$, which bounds the third coordinate. As in Step 1, the shell count at fixed $(V_1,V_2,k,g)$ is at most
\begin{equation}
  \begin{cases}
    \Bigl(\dfrac{V_1V_2^{1/2}}{g} + 1\Bigr)\Bigl(\dfrac{X^{1/3}}{V_1^{1/2}V_2^{1/2}} + 1\Bigr)\Bigl(\dfrac{gX^{1/2}}{V_1V_2^{3/2}} + 1\Bigr) & (g \ge \sqrt k),\\[10pt]
    \Bigl(\dfrac{gV_1}{V_2^{1/2}} + 1\Bigr)\Bigl(\dfrac{X^{1/3}}{V_1^{1/2}V_2^{1/2}} + 1\Bigr)\Bigl(\dfrac{X^{1/2}}{gV_1V_2^{1/2}} + 1\Bigr) & (g < \sqrt k),
  \end{cases}
\end{equation}
up to constants. Summing over $g \mid k$ and $k < 2V_2$ bounds the shell by
\begin{align*}
  &\ll \frac{X^{5/6}\log X}{(V_1V_2)^{1/2}} + X^{1/3}(V_1V_2)^{1/2} + V_1V_2 + X^{1/2}\log X\\
  &\quad + \frac{X^{5/6}}{V_1^{3/2}} + \frac{X^{1/2}V_2^{1/2}}{V_1} + \frac{X^{1/3}V_2^{1/2}\log X}{V_1^{1/2}} + V_2\log X.
\end{align*}
Over $V_1V_2 \le X^{2/3 - 2\beta}$ and $V_2 \gg R_0X^{1/6}$, this sums to $\ll R_0^{-1/2}X^{2/3}\log X + X^{2/3 - \beta}\log X + X^{7/12}\log X$.

*Step 3: pinch-scale shells off the window.* The other $O((\log X)^2)$ shells have $X^{1/3 - 3\beta} < V_1 \le V_2 \le X^{1/3 + \beta}$ and $V_2 > X^{1/3 - \beta}$. Put $K_{\min} := X^{1/3 - 4\beta}$ and $\lambda := X^{3\beta}$. For $k < K_{\min}$, summing (eq:NOO) gives terms at most $X^{2/3 - \beta/2}$ plus $O(X^{1/2}\log X)$. For $k \ge K_{\min}$ with $g \notin [\lambda^{-1}\sqrt k, \lambda\sqrt k]$, the restricted sums in (eq:divsums) save $\lambda$ on the two leading terms, giving $X^{2/3 - \beta}$, while the other terms are $O(X^{7/12})$. In total this is $O(X^{2/3 - \beta/2}(\log X)^2)$.

*Step 4: the pinch window* $k \in [K_{\min}, 2V_2)$, $q, g \in [\lambda^{-1}\sqrt k, \lambda\sqrt k]$. Fix the shell and $(q,g)$, so that $\min(g,q) \ge X^{1/6 - 5\beta}$. Let $I_k$ be the set of admissible $x_1$, an interval of length $\le V_1$. Put $H_* := \lfloor X^{1/21}\rfloor$ and cut $[-X^{1/3},X^{1/3}]$ into $M \asymp \lambda H_*X^{1/3}V_1^{-1/2}k^{-1/2}$ intervals $[A_j - H_A, A_j + H_A]$. The expansion $y_i = x_i^{3/2} + \frac A2x_i^{-1/2} + O(X^{1/2}V_1^{-3/2})$ shows that $m_2$ and $m_1$ lie within $1/(2H_*)$ of
\begin{gather*}
  \mu_{2,j}(x_1) := \frac{f_j(x_1 + k) + f_j(x_1)}{g}, \qquad \mu_{1,j}(x_1) := \frac{f_j(x_1 + k) - f_j(x_1)}{q},\\
  f_j(u) := u^{3/2} + \frac{A_j}{2}u^{-1/2}.
\end{gather*}
Since $(m_2,m_1)$ is then determined by $(k,q,g,j,x_1)$, Lemma~(lem:expsum)(lem:expsum-fejer) bounds the count by
\begin{equation}
  \frac{\pi^4}{16H_*^2}\Bigl(\#I_k + \sum_{(h_2,h_1) \ne (0,0)}\Bigl|\sum_{x_1 \in I_k}e\bigl(\alpha f_j(x_1 + k) + \gamma f_j(x_1)\bigr)\Bigr|\Bigr),
\end{equation}
where $\alpha := h_2/g + h_1/q$ and $\gamma := h_2/g - h_1/q$. Let $\phi$ be the phase and $A_{\mathrm{mag}} := \max(\abs\alpha,\abs\gamma)$. Then $A_{\mathrm{mag}} \asymp_\lambda H/\sqrt k$ with $H := \max\abs{h_i}$, and the leading parts of $\phi''$ and $\phi'''$ are $\frac34P$ and $-\frac38Q$, where $P := \alpha(t + k)^{-1/2} + \gamma t^{-1/2}$ and $Q := \alpha(t + k)^{-3/2} + \gamma t^{-3/2}$. The Wronskian identities
\[
  P(t) - (t + k)Q(t) = -\gamma kt^{-3/2}, \qquad P(t) - tQ(t) = \alpha k(t + k)^{-3/2}
\]
show that at every $t$ either $\abs{\phi''} \ge \Lambda_2^* := \frac{3}{16}A_{\mathrm{mag}}k(2V_2)^{-3/2}$ or $\abs{\phi'''} \ge \Lambda_2^*/(4V_2)$, the $A_j$-corrections being smaller by $X^{1/3}V_1^{-2}$. Moreover $\phi'''$ vanishes at most once, by monotonicity of $\frac32\log\frac{t + k}{t}$ up to these corrections. So the set where $\abs{\phi''}$ is below the threshold $\Lambda_2 := (\Lambda_2^*(M_2V_1 + 6)/(4V_2))^{2/3}$, with $M_2 := 2A_{\mathrm{mag}}V_1^{-1/2}$, consists of at most two short intervals. On the at most three complementary intervals, Lemma~(lem:expsum)(lem:expsum-vdc) applies, and
\[
  \Bigl|\sum_{x_1 \in I_k}e(\phi(x_1))\Bigr| \ll (M_2V_1 + 6)^{2/3}\Bigl(\frac{\Lambda_2^*}{4V_2}\Bigr)^{-1/3} + 1.
\]
Summing over $(h_1,h_2)$, multiplying by $M$, and summing over $qg = k < 2V_2$ bounds the shell by
\begin{align*}
  &\ll \frac{\lambda X^{1/3}(V_1V_2)^{1/2}\log X}{H_*} + \lambda^{4/3}H_*^{4/3}X^{1/3}V_1^{-1/6}V_2^{5/6}(\log X)^2\\
  &\quad + \lambda^{4/3}H_*^{2/3}X^{1/3}V_1^{-1/2}V_2^{7/6}\log X + \lambda H_*X^{1/3}(V_2/V_1)^{1/2}\log X.
\end{align*}
At $H_* \asymp X^{1/21}$, $\lambda = X^{3\beta}$, $V_1 > X^{1/3 - 3\beta}$ and $V_2 \le X^{1/3 + \beta}$, this is $\ll X^{13/21 + 16\beta/3}(\log X)^2$. Summing over the shells proves (eq:pinch).

## Pairs and triples of small points

In this section $R \in [8, \frac13X^{1/6}]$ is arbitrary, with $U_0 = RX^{1/6}$; we later take $R = 8X^{1/210}$.

**Lemma.** 
Let
\[
  \sigma_*(k) := \sum_{\substack{qg = k\\ 2 \nmid q}}\frac{\varphi(q)}{2q} + \sum_{\substack{qg = k\\ 2 \mid q,\ 2 \mid g}}\frac{\varphi(q)}{q}.
\]
Then
\begin{equation}
  M_+(X;U_0) = \frac12X^{1/3}\sum_{-2X^{1/6} < x_1 < x_1 + k \le U_0}\sigma_*(k)\,W\bigl(x_1h, (x_1 + k)h\bigr) + O\bigl(R^{7/2}X^{7/12}\bigr).
\end{equation}

**Proof.** 
Singular curves change $M_+$ by $O(R^2X^{1/2})$. The map, given by $(x_1,y_1,x_2,y_2) \mapsto (x_1,q,g,m_2,m_1)$ of (eq:chord) is a bijection onto the integer tuples with $m_2 \ge 1$, $\gcd(m_2,q) = 1$, $gm_2 > q\abs{m_1}$, $gm_2 \equiv qm_1 \pmod 2$, $\abs{m_1m_2 - S(x_1,x_2)} \le A_X$ and $\abs{Q_{x_1,x_2}(qm_1,gm_2)} \le B_X$. If $2 \mid q$ and $2 \nmid g$, there are no solutions. In the remaining cases the parity condition is either automatic or is $m_1 \equiv gm_2 \pmod 2$. Möbius inversion over $e \mid q$ removes the coprimality, giving the weights $\varphi(q)/q$ and $\varphi(q)/(2q)$.

For fixed $(x_1,q,g)$ the region $\Omega$ in the $(m_2,m_1)$-plane has $0 < m_2 \ll R^{3/2}X^{1/4}/g$ and $\abs{m_1} \le M_1 := 2R\sqrt{g/q}\,X^{1/6}$. Each $m_2$-slice is a union of at most two intervals, because $\{\abs Q \le B_X\}$ is a quadratic condition in $m_1$. Its length, written via clipped $\max/\min$ of monotone pieces, has variation $O(M_1)$. Applying (eq:V2) along $m_2 \in e\Z$ replaces the lattice count by $\Area(\Omega)/e$ with error $O(R^{3/2}X^{1/4}/(ge) + M_1)$, which sums to $O(R^{7/2}X^{7/12})$. Finally $(m_2,m_1) \mapsto (A,B)$ has Jacobian $-2y_1y_2$, so
\[
  \Area(\Omega) = \frac12X^{1/3}W(x_1h, x_2h)
\]
after replacing $(A_X,B_X)$ by $(X^{1/3},X^{1/2})$, which costs $O(R^{3/2}X^{5/12}\log X + R^2X^{1/3}(\log X)^2)$.

**Lemma.** 
For $w > 0$ put $F(w) := \int_{-2}^{\infty}W(u_1,u_1 + w)\,du_1$ and $G(w) := (\log w)F(w)$. Then

  
-  $\Var_{u_1}W(u_1,u_1 + w) \ll 1 + \log(4/w)$ for $w \le 4$ and $\ll w^{-3/2}$ for $w \ge 4$;
  
-  $F(w) \ll 1 + \log(4/w)$ for $w \le 4$, $F(w) \ll w^{-3/2}$ and $F$ decreases for $w \ge 4$, and the truncation of $F$ at $u_1 + w \le R$ differs from $F$ by $\ll R^{-2}$ for $w \le R/2$ and by $\ll (R + w)^{-3/2}$ for $w > R/2$;
  
-  for $h \in (0,10^{-3}]$,
  \[
    \Var_{[h,\infty)}F + \sum_{k \ge 1}k^{1/2}\abs{F(kh) - F((k+1)h)} \ll h^{-1/2}, \qquad \Var_{[h,\infty)}G \ll h^{-1/2}\log\frac1h,
  \]
  together with $\int_0^h\abs G \ll h(\log\frac1h)^2$ and $\int_0^\infty G = I_{\log}$.

**Proof.** 
Substitute $v := S(u_1,u_1 + w) + a$. This freezes $\alpha_2 - \alpha_1 = wv$ and gives
\[
  W(u_1,u_1 + w) = \int\mathbf 1_{\abs{v - S} \le 1}J\bigl(m(u_1,w,v); w\abs v\bigr)\,dv, \qquad J(y;\delta) := \int_{(y-1)_+}^{(y+1)_+}\frac{dt}{\sqrt{t(t + \delta)}},
\]
where $m := \min(\alpha_1,\alpha_2)$ is a cubic in $u_1$ and a quadratic in $w$. The function $y \mapsto J(y;\delta)$ is unimodal with maximum $J_{\max}(\delta) \ll 1 + \log_+(1/\delta)$, and $0 \le -\partial_\delta J \le 1/\delta$. Moreover $\abs{J(y_2;\delta) - J(y_1;\delta)} \le \delta^{-1/2}\abs{\int_{y_1}^{y_2}\tilde\psi}$ with $\tilde\psi(y) := \mathbf 1_{y > -1}(y + 1)^{-1/2} + \mathbf 1_{y > 1}(y - 1)^{-1/2}$.

(lem:F-var) follows from unimodality and the bounded number of monotone pieces, with (eq:Wbound) on $[2,\infty)$. (lem:F-size) follows by integrating (eq:Wbound). For (lem:F-sum), the tail $u_1 \ge 2$ is monotone in $w$, and on $[4,\infty)$ summation by parts with $F(kh) \ll (kh)^{-3/2}$ suffices. For the core $u_1 \in [-2,2]$ and $w \le 5$, the three properties of $J$ bound each increment. The indicator jumps at most four times in $w$, and the $\tilde\psi$-integrals sum to $O(1)$. After weighting by $k^{1/2}$, the factor $k^{1/2}/\sqrt{kh\abs v}$ becomes $(h\abs v)^{-1/2}$. The bounds for $G$ follow from $\abs{G(t_2) - G(t_1)} \le \log(t_2/t_1)F(t_2) + \abs{\log t_1}\abs{F(t_2) - F(t_1)}$, and $\int_0^\infty G = I_{\log}$ follows from Fubini's theorem.

**Lemma.** 
Let $\Sigma(k) := \sum_{n \le k}\sigma_*(n)$ and $C_0 := 2\gamma - 1 - \zeta'(2)/\zeta(2) - \frac13\log 2$. Then $\Sigma(k) = \frac{3}{\pi^2}k(\log k + C_0) + O(k^{1/2})$.

**Proof.** 
Let $\tilde\sigma(n) := \sum_{qg = n}\varphi(q)/q = \sum_{dm = n}\frac{\mu(d)}{d}\tau(m)$. Since $\varphi(2^r)/2^r = \frac12$ for $r \ge 1$, one checks $\sigma_* = h_2 * \tilde\sigma$, where $h_2$ is supported on powers of $2$ with $h_2(1) = \frac12$, $h_2(2) = -\frac14$ and $h_2(2^j) = 3/2^{j+1}$ for $j \ge 2$. The hyperbola method gives $\sum_{m \le T}\tau(m) = T(\log T + 2\gamma - 1) + O(\sqrt T)$. Hence, using $\sum\mu(d)d^{-2} = 6/\pi^2$ and $\sum\mu(d)(\log d)d^{-2} = \zeta'(2)/\zeta(2)^2$,
\[
  \sum_{n \le T}\tilde\sigma(n) = \frac{6}{\pi^2}T\Bigl(\log T + 2\gamma - 1 - \frac{\zeta'(2)}{\zeta(2)}\Bigr) + O(T^{1/2}).
\]
Convolving with $h_2$, for which $\sum_jh_2(2^j)2^{-j} = \frac12$ and $\sum_jjh_2(2^j)2^{-j} = \frac16$, gives the claim.

**Proposition.** 
We have
\begin{equation}
\begin{aligned}
  M_+(X;U_0) &= c_2^*X^{2/3}\log X + c_{2,0}X^{2/3}\\
  &\quad + O\bigl(R^{-1/2}X^{2/3}\log X + R^{7/2}X^{7/12} + X^{7/12}\log X\bigr).
\end{aligned}
\end{equation}

**Proof.** 
For each $k$, apply (eq:V2) to the $x_1$-sum in (eq:chordsum), using Lemma~(lem:F)(lem:F-var) and the divisor sums; the error is $O(X^{1/2}\log X)$. Then remove the truncation at $R$ using Lemma~(lem:F)(lem:F-size). This gives
\[
  M_+(X;U_0) = \frac12X^{1/2}\sum_{k \ge 1}\sigma_*(k)F(kh) + O\bigl(R^{-1/2}X^{2/3}\log X + R^{7/2}X^{7/12}\bigr).
\]
Abel summation with Lemma~(lem:hyperbola) writes the sum as
\begin{gather*}
  \frac{3}{\pi^2}\bigl(\log\tfrac1h + C_0\bigr)T_1 + \frac{3}{\pi^2}T_2 + T_3, \qquad\text{where}\\
  T_1 := \sum_{k \ge 1}F(kh), \qquad T_2 := \sum_{k \ge 1}k\log(kh)\bigl(F(kh) - F((k+1)h)\bigr),
\end{gather*}
with $T_3 \ll \sum k^{1/2}\abs{F(kh) - F((k+1)h)} \ll X^{1/12}$. By (eq:V2) and Lemma~(lem:F)(lem:F-sum),
\[
  T_1 = h^{-1}\int_0^\infty F + O(h^{-1/2}) = 4\pi^2c_2^*X^{1/6} + O(X^{1/12}).
\]
Summation by parts gives $T_2 = T_1 + I_{\log}X^{1/6} + O(X^{1/12}\log X)$. Since $\log\frac1h + C_0 + 1 = \frac16\log X + 2\gamma - \zeta'(2)/\zeta(2) - \frac13\log 2$, substituting proves (eq:pairs).

Every triple of points causes the same discrepancy between pairs and curves (Lemma~(lem:bridge)). Collinear triples are split off because they are as common as pairs: by (eq:cubic) below they are parametrized by four integers $(x_1,x_2,\lambda,\mu)$ ranging over boxes of sizes $X^{1/6}$, $X^{1/6}$, $X^{1/12}$ (as $\lambda^2 = x_1 + x_2 + x_3$) and $X^{1/4}$, so they number $\asymp X^{2/3}$. A non-collinear triple imposes an independent integrality condition and contributes less (Proposition~(prop:noncol)). For a curve $E = (A,B)$, let $P(E) := \{(x,y) \in \Z^2 : \abs x \le U_0,\ y > 0,\ y^2 = x^3 + Ax + B\}$. A $3$-subset of $P(E)$ is *$\pm$-collinear* if the points $(x_i,\epsilon_iy_i)$ are collinear for some signs $\epsilon_i$, and *non-collinear* otherwise. Let $\Mcol(X;U_0)$ and $\Mnc(X;U_0)$ be the total numbers of such subsets over $E \in \cE(X)$.

**Proposition.** 
We have $\Mcol(X;U_0) = \ccol X^{2/3} + O(R^{-1/2}X^{2/3} + R^{7/2}X^{7/12})$.

**Proof.** 
If $\epsilon_iy_i = \lambda x_i + \mu$, then
\begin{equation}
  x^3 + Ax + B - (\lambda x + \mu)^2 = (x - x_1)(x - x_2)(x - x_3),
\end{equation}
so $\lambda^2 = x_1 + x_2 + x_3$, $A = e_2(x) + 2\lambda\mu$ and $B = \mu^2 - x_1x_2x_3$. Hence $\lambda, \mu \in \Z$, and after normalizing $\lambda \ge 0$ the data $(x_1,x_2,\lambda,\mu)$ determine the triple uniquely. Horizontal lines ($\lambda = 0$), singular curves and points with $y_i = 0$ contribute $O(R^2X^{1/2} + X^{7/12})$. The remaining $4$-tuples are lattice points in the scaled region
\begin{align*}
  \cD(R) := \bigl\{(u_1,u_2,\ell,m) :{}& \ell > 0,\ -2 < u_1 < u_2 < u_3 := \ell^2 - u_1 - u_2 \le R,\\
  & \abs{e_2(u) + 2\ell m} \le 1,\ \abs{m^2 - e_3(u)} \le 1\bigr\}.
\end{align*}
Iterated application of (eq:V2) in $\mu$, $x_1$, $x_2$ and $\lambda$ gives $\Mcol = X^{2/3}\Vol_4\cD(R) + O(R^{7/2}X^{7/12})$; each slice has $O(1)$ monotone pieces and partial variations $O(R^{3/2})$.

To evaluate the volume, fix $u_1 < u_2$ and map $(\ell,m) \mapsto (a,b)$ via (eq:cubic). The Jacobian is $4(\ell u_1 + m)(\ell u_2 + m)$, and on each of the four sign sheets the map is a diffeomorphism with Jacobian $4\sqrt{V(u_1)V(u_2)}$, where $V(u) := u^3 + au + b$. So $\Vol_4\cD(\infty)$ is $\frac12$ times the integral over $(a,b) \in [-1,1]^2$ of the measure $\mu := du_1\,du_2/(4\sqrt{V(u_1)V(u_2)})$ on ordered pairs of real points of $E_{a,b}$ with $u_1 < u_2 < u_3$, where the third point of the chord is $(u_3,v_3)$. The swap $(P_1,P_2) \mapsto (P_2,P_1)$ preserves $\mu$, and so does $(P_1,P_2) \mapsto (P_2,P_3)$. For the latter, differentiating (eq:cubic) at $u = u_1$ gives
\[
  \frac{\partial u_3}{\partial u_1} = -\frac{v_3}{v_1}.
\]
These two maps generate a free $S_3$-action on $(E_{a,b}(\R))^2$ minus a null set. Each of the six orderings therefore has measure $\frac16\Omega_\R(E_{a,b})^2$, so
\[
  \Vol_4\cD(\infty) = \frac{1}{12}\iint\Omega_\R(E_{a,b})^2\,da\,db = \ccol.
\]
The truncation $u_3 \le R$ costs at most $2\sqrt2\,\cS R^{-1/2}$, since $V(u) \ge \frac12u^3$ for $u \ge 8$.

## The inclusion--exclusion bridge and non-collinear triples

**Lemma.** 
For every $U_0 \ge 2X^{1/6}$,
\begin{equation}
\begin{aligned}
  -\#\cT_2(X) - \Mnc(X;U_0) &\le \bigl(S_+(X;U_0) - \#\Eint^{\le U_0}(X)\bigr) - \bigl(M_+(X;U_0) - \Mcol(X;U_0)\bigr)\\
  &\le 0.
\end{aligned}
\end{equation}

**Proof.** 
Fix $E$ and put $k_+ := \#P(E)$, with $T^{\mathrm{col}}$ and $T^{\mathrm{nc}}$ the numbers of $\pm$-collinear and non-collinear triples. The indicator of $E \in \Eint^{\le U_0}$ is $\mathbf 1_{k_+ \ge 1}$, except on $\cT_2(X)$, where it is $1$. So it suffices to show that $\Delta_3 := (k_+ - \mathbf 1_{k_+ \ge 1}) - \binom{k_+}{2} + T^{\mathrm{col}}$ satisfies $-T^{\mathrm{nc}} \le \Delta_3 \le 0$. For $k_+ \ge 1$, Pascal's rule gives $\Delta_3 = T^{\mathrm{col}} - \binom{k_+ - 1}{2} = \binom{k_+ - 1}{3} - T^{\mathrm{nc}}$, which proves the lower bound, and $\Delta_3 \le 0$ for $k_+ \le 3$.

For the upper bound with $k_+ \ge 4$, note that a pair of points extends to a $\pm$-collinear triple in at most two ways: one for the line through $(x_1,y_1),(x_2,y_2)$ and one for the line through $(x_1,-y_1),(x_2,y_2)$, each fixing $x_3$ by (eq:cubic). Hence $3T^{\mathrm{col}} \le k_+(k_+ - 1)$, and this gives $\Delta_3 \le 0$ for $k_+ \ge 5$.

For $k_+ = 4$ it remains to exclude $T^{\mathrm{col}} = 4$. In that case the two triples through $\{P_1,P_2\}$ use the two different lines, and the collinearity of $\{P_1,P_3,P_4\}$ forces one of four determinants $D_{\epsilon,\sigma}$ to vanish. Three of them factor as nonzero multiples of $(x_i - x_j)(x_k - x_l)$, and the fourth equals $2y_2(x_2 - x_1)^{-3}\psi_3(x_1)$, where $\psi_3(x) := 3x^4 + 6Ax^2 + 12Bx - A^2$. So $\psi_3(x_1) = 0$, and by symmetry $\psi_3(x_2) = 0$. But $\psi_3' = 12(x^3 + Ax + B)$, which is positive where points exist, while $\psi_3 < 0$ on the bounded real component. So $\psi_3$ has at most one zero where $x^3 + Ax + B > 0$, a contradiction.

**Lemma.** 
For integers $D, M \ge 1$, $\#\{(U,V) \in \Z_{>0}^2 : U^2 + DV^2 = M\} \le \tau(M)^2$.

**Proof.** 
Remove $g_0 := \gcd(U^2,M)$. This leaves a primitive representation $s_0u^2 + d_1v^2 = M_1$ with $u \equiv rv \pmod{M_1}$, where $r$ ranges over at most $\tau(M_1)$ square roots of $-d_1s_0^{-1}$ modulo $M_1$. Two solutions with the same $(g_0,r)$ satisfy $M_1 \mid uv' - u'v$ and $0 < uv', u'v < M_1$, so they coincide. Summing over $g_0 \mid M$ gives $\sum_{g_0 \mid M}\tau(M/g_0) \le \tau(M)^2$.

**Proposition.** 
For every $\varepsilon > 0$, $\Mnc(X;U_0) \ll_\varepsilon R^{31/8 + \varepsilon}X^{31/48 + \varepsilon}$.

**Proof.** 
Take a triple with $x_1 < x_2 < x_3$, and put $b := x_2 - x_1$, $a := x_3 - x_2$ and $c := a + b < H := 2RX^{1/6}$. By (eq:chord), $\abs{y_j - y_i} < 2RX^{1/6}\sqrt{x_j - x_i}$. Set $Z := R^2X^{1/5}$ and $T := R^{3/8}X^{1/16}$.

*Small $ab \le Z$.* Eliminating $A$ and $B$ gives the positive-definite identity
\[
  (ay_1)^2 + (ab)y_3^2 = aN, \qquad N := (a + b)y_2^2 + ab(a + b)(x_1 + x_2 + x_3).
\]
There are $O(R^{1/2}X^{5/12})$ choices of $(x_2,y_2)$ and $O(Z\log Z)$ choices of $(a,b)$, and then Lemma~(lem:quadform) leaves $\ll_\eta X^\eta$ choices of $(y_1,y_3)$. The total is $\ll R^{5/2 + \varepsilon}X^{37/60 + \varepsilon}$.

*Large $ab > Z$: chord factors.* Factor the three chords: $b_2 := \gcd(b, y_2 + y_1)$, $b_1 := b/b_2$, $m_2 := (y_2 + y_1)/b_2$, $m_1 := (y_2 - y_1)/b_1$, and likewise $(a_1,a_2,n_1,n_2)$ from $a$ and $y_3 \pm y_2$, and $(c_1,c_2,k_1,k_2)$ from $c$ and $y_3 \pm y_1$. Then
\[
  0 < m_2 < M_2 := \frac{4R^{3/2}X^{1/4}}{b_2}, \qquad \abs{m_1} < M_1 := 2R\sqrt{b_2/b_1}\,X^{1/6},
\]
the second from $b_1m_1^2 \le b_2\abs{m_1}m_2 < 4R^2b_2X^{1/3}$, and the same holds for $(n_1,n_2)$ and $(k_1,k_2)$. Comparing $A = m_1m_2 - S(x_1,x_2) = n_1n_2 - S(x_2,x_3) = k_1k_2 - S(x_1,x_3)$ gives
\begin{equation}
  n_1n_2 - m_1m_2 = c(3x_1 + a + 2b), \qquad k_1k_2 - m_1m_2 = a(3x_1 + b + c),
\end{equation}
while $2y_2 = b_2m_2 + b_1m_1 = a_2n_2 - a_1n_1$ and $2y_1 = b_2m_2 - b_1m_1 = c_2k_2 - c_1k_1$.

*Six congruences.* With pivot $x_2$, the data $(a_1,a_2,b_1,b_2)$, one of $m_1,m_2$, one of $n_1,n_2$, and $y_2$ recover the triple. Multiplying the first identity of (eq:pivots) by $a_2b_2$, $a_1b_1$, $a_1b_2$, $a_2b_1$ gives congruences $\kappa y_2 \equiv C \pmod Q$. With pivot $x_1$, the data $(b_1,b_2,c_1,c_2)$, one of $m_1,m_2$, $k_2$ and $y_1$ recover the triple, and multiplying the second identity by $b_1c_1$, $b_2c_1$ gives two more:
\begin{center}
\begin{tabular}{@{}llll@{}}
\toprule
 & modulus $Q$ & congruence & leading coefficient\\
\midrule
P2-1 & $a_2b_2c$ & $2ry_2 + a_1b_2n_1^2 + a_2b_1m_1^2 \equiv 0$ & $r = b_2n_1 - a_2m_1$\\
P2-2 & $a_1b_1c$ & $-2sy_2 + a_2b_1n_2^2 + a_1b_2m_2^2 \equiv 0$ & $s = b_1n_2 + a_1m_2$\\
P2-3 & $a_1b_2c$ & $-2s_3y_2 + a_2b_2n_2^2 + a_1b_1m_1^2 \equiv 0$ & $s_3 = b_2n_2 + a_1m_1$\\
P2-4 & $a_2b_1c$ & $-2s_4y_2 + a_1b_1n_1^2 + a_2b_2m_2^2 \equiv 0$ & $s_4 = a_2m_2 - b_1n_1$\\
P1-2 & $b_1c_1a$ & $2s^{(1)}y_1 + b_1c_2k_2^2 - b_2c_1m_2^2 \equiv 0$ & $s^{(1)} = c_1m_2 - b_1k_2$\\
P1-3 & $b_2c_1a$ & $-2s^{(1)}_3y_1 + b_2c_2k_2^2 - b_1c_1m_1^2 \equiv 0$ & $s^{(1)}_3 = b_2k_2 + c_1m_1$\\
\bottomrule
\end{tabular}
\end{center}
Here $s > 0$, and each other coefficient is a nonzero multiple of a combination such as $a_1b_1r = b(y_3 - y_2) - a(y_2 - y_1)$, $a_2b_1s_3 = b(y_3 + y_2) + a(y_2 - y_1)$, $a_1b_2s_4 = b_2c_2s^{(1)} = a(y_2 + y_1) - b(y_3 - y_2)$ or $b_1c_2s^{(1)}_3 = b(y_3 + y_2) + a(y_2 - y_1)$. Such a combination vanishes exactly when two chord slopes through $(x_i, \pm y_i)$ agree, so non-collinearity makes all six coefficients nonzero.

*Counting tools.* For $\kappa \ne 0$, the congruence $\kappa y \equiv C \pmod Q$ has at most $\frac{\Delta}{Q}\sum_{d \mid Q,\, d \mid \kappa}d + 1$ solutions in an interval of length $\Delta$. For $g := \gcd(c_1,c_2) \mid S$, the equation $c_1u + c_2v = S$ has at most $\min(gL_u/c_2, gL_v/c_1) + 1$ solutions with $u, v$ in intervals of lengths $L_u, L_v$. For $1 \le T_0 \le \sqrt H$ we also use
\begin{equation}
  \sum_{u \le T_0}\sqrt u\sum_{u \le v \le H/u}\frac{1}{\sqrt v} \le 2T_0\sqrt H, \qquad \sum_{u \le T_0}\sum_{u < v \le H/u}\frac1v \le T_0\Bigl(\log\frac{H}{T_0^2} + 2\Bigr).
\end{equation}
Fix $\eta := \min(\frac{1}{40}, \frac{\varepsilon}{12})$, so $\tau(n) \ll_\eta X^{\eta}$ for all $n$ that occur. We split into Case~I (all of $a_1,a_2,b_1,b_2,c_1 > T$), Case~II ($\min(a_1,a_2,b_1,b_2) \le T$) and Case~III ($a_1,a_2,b_1,b_2 > T \ge c_1$). In Case~III, $a, b > T^2$ gives $c > 2T^2$, hence $c_2 > 2T > c_1$, so pivot $x_1$ needs only $k_2$.

*The ``$+1$'' terms.* In Case~I with P2-2, the relation $a_2n_2 - b_2m_2 = c_1k_1$ gives $a_2n_2 \equiv b_2m_2 \pmod{c_1}$, where $\gcd(a_2,c_1) \mid \gcd(a,b)$. So
\[
  \#(m_2,n_2) \ll \frac{R^3X^{1/2}\gcd(a,b)}{T^3} + \frac{R^{3/2}X^{1/4}}{T},
\]
and summing over $a, b < H$ with
\[
  \sum_{a,b<H}\gcd(a,b) \le H^2(1 + \log H)
\]
gives $\ll_\eta R^{31/8 + 3\eta}X^{31/48 + \eta}\log X$. In Cases~II and~III, choose $m_1$ if $b_2 \le b_1$ and $m_2$ otherwise, and likewise for $a$ (or $k_2$ in Case~III). By (eq:hypsums), the unrestricted factor sum ($T_0 = \sqrt H$) is $\ll R^2X^{1/3}$ and the factor sum restricted to $\le T$ ($T_0 = T$) is $\ll R^{3/2}X^{1/4}T\log X$. Their product is
\[
  R^2X^{1/3} \cdot R^{3/2}X^{1/4}T\log X = R^{31/8}X^{31/48}\log X \qquad (T = R^{3/8}X^{1/16}).
\]
The two extreme terms $R^5X^{5/6}T^{-3}$ and $R^{7/2}X^{7/12}T$ agree exactly when $T^4 = R^{3/2}X^{1/4}$, which is the choice of $T$.

*The main terms*, with $\Delta := 2R^{3/2}X^{1/4}$. In P2-2, Cramer inversion of
\[
  a_1m_2 + b_1n_2 = s < \frac{4R^{3/2}X^{1/4}Q_2}{ab}, \qquad -b_2m_2 + a_2n_2 = y_3 - y_1 =: r_0, \quad \abs{r_0} < 2RX^{1/6}\sqrt c,
\]
pins $r_0$ modulo $c/\gcd(b_1,c)$. This gives, per divisor $d \mid Q_2$,
\[
  \ll \frac{R^4X^{2/3}\gcd(a,b)}{ab\sqrt{a + b}} + \frac{R^3X^{1/2}}{ab}.
\]
Write $a = ga'$ and $b = gb'$ with $g^2a'b' > Z$, and insert the factor $(g^2a'b'/Z)^{1/4 - 4\eta} > 1$. The sum is then
\[
  \ll_\eta R^4Z^{-1/4 + 4\eta}X^{2/3} + R^{3 + 5\eta}X^{1/2 + 5\eta/6}(\log X)^2 \ll_\eta R^{7/2 + 8\eta}X^{37/60 + 4\eta/5}.
\]
The choice $Z = R^2X^{1/5}$ makes this $X$-exponent $37/60$ equal to that of the small-$ab$ case. In P2-1, P2-3, P2-4 and P1-3 we use the interval lengths $\Delta$, $2RX^{1/6}\sqrt a$ (as $2y_2 = a_2n_2 - (y_3 - y_2)$), $2RX^{1/6}\sqrt b$ and $2RX^{1/6}\sqrt c$ (as $2y_1 = c_2k_2 - (y_3 - y_1)$). Each $d$-contribution is then
\[
  \ll \frac{R^{7/2}X^{7/12}\gcd(a,b)}{\sqrt{ab}\,(a + b)} \quad\text{or}\quad \ll \frac{R^{7/2}X^{7/12}\gcd(a,b)}{a\sqrt{b(a + b)}}
\]
plus lower-order terms, which sum to $\ll_\eta R^{7/2 + 5\eta}X^{7/12 + 5\eta/6}(\log X)^3$. In P1-2, which arises only in Case~III where $a > T^2$, Cramer inversion of $c_1m_2 - b_1k_2 = s^{(1)}$ and $-b_2m_2 + c_2k_2 = y_3 - y_2$ pins $y_3 - y_2$ modulo $a/\gcd(b_1,a)$. Per $d$ this gives $\ll R^4X^{2/3}\gcd(a,b)a^{-3/2}b^{-1} + R^3X^{1/2}(ab)^{-1}$, which sums over $b < H$ and $a > T^2$ to $\ll_\eta R^{4 + 5\eta}X^{2/3 + 5\eta/6}T^{-1}(\log X)^2 = R^{29/8 + 5\eta}X^{29/48 + 5\eta/6}(\log X)^2$.

Every term carries $R$-exponent at most $31/8$, $X$-exponent at most $31/48$, and an $\eta$-factor at most $R^{10\eta}X^{5\eta/3}$. Since $10\eta, \frac53\eta < \varepsilon$, this proves the proposition.

## The descent for large points

For a curve all of whose integral points have $\abs x > X^{1/2}$, we take an integral point $(x_*,y_*)$ with $\abs{x_*}$ least. Unlike the point of least canonical height used in \cite{Le26}, this needs neither Siegel's nor the Nagell--Lutz theorem. The skewed reduction, quotient-form, and divisor-count framework in this section (Propositions~(prop:reduce)--(prop:deep) and Lemma~(lem:quot)) is adapted from our companion paper~\cite{Le26}. The price is the divisor locus
\[
  \cD(X) := \{(A,B) \in \cE(X) : 3Au^2 + 9Bu = A^2 \text{ for some } u \in \Z \setminus \{0\}\},
\]
on which a point $Q$ with $2Q = \pm(x_*,y_*)$ can have abscissa exactly $4x_*$.

**Proposition.** 

  
-  $\#\cD(X) \ll_\varepsilon X^{1/3 + \varepsilon}$.
  
-  Let $(A,B) \in \Eint(X) \setminus (\cT_2(X) \cup \cD(X))$ have all integral points with $\abs x > X^{1/2}$, and let $(x_*,y_*)$ minimize $\abs{x_*}$ with $y_* \ge 0$. Then $x_* > X^{1/2}$, $y_* > 0$, and $f(t) := t^4 - 6x_*t^2 + 8y_*t - (4A + 3x_*^2)$ is irreducible over $\Q$ with a positive real root. Its homogenization $\widetilde F$ satisfies
  \begin{equation}
  \begin{gathered}
    I(\widetilde F) = -48A, \qquad J(\widetilde F) = -1728B,\\
    \Delta(\widetilde F) = -4096(4A^3 + 27B^2), \qquad \cK_{\widetilde F}(1,0) = 144x_*,
  \end{gathered}
  \end{equation}
  where for $G = \sum a_ix^{4-i}y^i$ we use $I = 12a_0a_4 - 3a_1a_3 + a_2^2$, $J = 72a_0a_2a_4 + 9a_1a_2a_3 - 27a_0a_3^2 - 27a_1^2a_4 - 2a_2^3$, $\Delta = (4I^3 - J^2)/27$ and $\cK_G = (\partial_{xy}G)^2 - \partial_{xx}G\,\partial_{yy}G$.

**Proof.** 
(prop:descent-D) Here $A \ne 0$, $u \mid A^2$, and $(A,u)$ fixes $B$, so $\#\cD(X) \le 2\sum_{1 \le \abs A \le X^{1/3}}\tau(A^2)$.

(prop:descent-irr) We have $x_* > X^{1/2}$ by Lemma~(lem:basic), and $y_* \ne 0$ because $(A,B) \notin \cT_2(X)$. The identities (eq:invariants) are direct; for example $J(\widetilde F) = 1728(x_*^3 + Ax_* - y_*^2)$. Since $f(0) < 0$, $f$ has a positive root.

*No rational root.* If $f(r) = 0$, then $r \in \Z$ and $r \equiv x_* \pmod 2$, so $u := \frac12(r^2 - x_*)$ and $v := \frac12(r^3 - 3rx_* + 2y_*)$ are integers. Direct expansion gives
\begin{align*}
  v^2 - (u^3 + Au + B) &= (y_*^2 - x_*^3 - Ax_* - B) + \tfrac18(r^2 - 3x_*)f(r),\\
  4x_*(u^3 + Au + B) - (u^4 - 2Au^2 - 8Bu + A^2) &= -\tfrac{1}{16}f(r)\bigl(f(r) - 16y_*r\bigr)\\
  &\qquad - 4r^2(y_*^2 - x_*^3 - Ax_* - B),
\end{align*}
and both right-hand sides vanish. So $(u,v) \in E_{A,B}(\Z)$, and minimality gives $u \ge x_* > 6X^{1/3}$. Then
\[
  4x_* - u = \frac{A^2 - 3Au^2 - 9Bu}{u^3 + Au + B}
\]
is an integer of absolute value less than $(\frac36 + \frac{9}{36} + \frac{1}{216})/(1 - \frac{1}{36} - \frac{1}{216}) < 1$. Hence it vanishes, which puts $(A,B)$ in $\cD(X)$, a contradiction.

*No quadratic factors.* If $f = (t^2 + pt + q_1)(t^2 - pt + q_2)$ over $\Q$, put $x_0 := x_* - p^2/4$. Eliminating $q_1,q_2$ from the coefficient equations gives $(x_* - x_0)(x_*^2 + x_*x_0 + x_0^2 + A) = y_*^2$, that is, $x_0^3 + Ax_0 + B = 0$, which contradicts $(A,B) \notin \cT_2(X)$.

Let $H_0 := \max(\abs{I(\widetilde F)}^{1/2}, \abs{J(\widetilde F)/2}^{1/3})$, so $H_0 \asymp \max(\abs A^{1/2},\abs B^{1/3}) \ll X^{1/6}$ and $1 \le \abs{\Delta(\widetilde F)} \ll X$. The coefficients of $\widetilde F$ grow like $x_*^2$. Reduction replaces $\widetilde F$ by an equivalent form whose coefficients are $O(H_0)$ after a diagonal rescaling by a skew parameter $s$. The parameter $s$ is the height of the Gauss-reduced basis in the cusp, so it is at least $(3/4)^{1/4}$, and $a_0 \ne 0$ will bound it above by $(c_0H_0)^{1/4}$. The size of $x_*$ moves into the vector at which the reduced form takes the value $1$, measured by the skewed size
\[
  \Usk := \max\bigl(s^{-1}\abs{x_1},\ s\abs{x_2}\bigr).
\]

**Proposition.** 
There are absolute constants $c_0, c_1$, $\gamma \in \GL_2(\Z)$ and $s \ge s_{\min} := (3/4)^{1/4}$ such that $F = \sum a_ix^{4-i}y^i := \widetilde F \circ \gamma^{-1}$ and the primitive vector $(x_1,x_2)^{\mathsf T} := \gamma(1,0)^{\mathsf T}$ satisfy $\abs{a_i} \le c_0H_0s^{2i-4}$, $a_0 \ne 0$ and $s \le (c_0H_0)^{1/4}$, and
\begin{equation}
\begin{gathered}
  F(x_1,x_2) = 1, \qquad I(F) = -48A, \qquad J(F) = -1728B,\\
  144x_* = \cK_F(x_1,x_2) \le c_1H_0^2\Usk^4.
\end{gathered}
\end{equation}

**Proof.** 
The relations in (eq:represent) other than the last inequality hold for every $\gamma \in \GL_2(\Z)$, by covariance: $I$ and $J$ are invariant up to $(\det)^4$ and $(\det)^6$, and $\cK_{G \circ M}(v) = (\det M)^2\cK_G(Mv)$.

Let $\theta > 0$ be a root of $f$ and rotate by $k_0 \in \SO_2(\R)$ sending $(1,0)$ to the direction $(\theta,1)$. The resulting form $bx^3y + cx^2y^2 + dxy^3 + ey^4$ has $b \ne 0$, since otherwise $\Delta = 0$. A shear removes $c$, and a diagonal matrix of determinant $\pm1$ gives $M$ with $\det M = \pm1$ and $\widetilde F \circ M = H_0f_0$, where
\[
  f_0 = x^3y - \frac{I}{3H_0^2}xy^3 - \frac{J}{27H_0^3}y^4,
\]
whose coefficients are at most $1$ in absolute value. Gauss-reduce the unimodular lattice $M^{-1}\Z^2$ and write the reduced basis as $M^{-1}\gamma^{-1} = k_1\bigl(\begin{smallmatrix}s^{-1} & t\\ 0 & s\end{smallmatrix}\bigr)$ with $k_1$ orthogonal and $\abs t \le \frac12s^{-1}$. Since $\abs{w_1} \le \abs{w_2}$, we get $s \ge s_{\min}$. Then
\[
  F(x,y) = H_0(f_0 \circ k_1)\bigl(s^{-1}(x + sty), sy\bigr),
\]
and the shear by $\abs{st} \le \frac12$ moves the coefficient of index $j$ only into indices $i \ge j$, with weights $O(s^{2(j-i)}) = O(1)$. This gives $\abs{a_i} \ll H_0s^{2i-4}$. Irreducibility gives $a_0 \ne 0$, and $1 \le \abs{a_0}$ bounds $s$. Finally $\cK_F(x_1,x_2) = \cK_{F_{\mathrm{sk}}}(s^{-1}x_1, sx_2)$ with $F_{\mathrm{sk}}(Y_1,Y_2) := F(sY_1, s^{-1}Y_2)$, whose coefficients are $O(H_0)$.

The reduction does not bound $\Usk$. That bound comes from Hypothesis~H applied to the roots of $f$, together with Landau's inequality \cite{Lan05} for the leading coefficient of a unit-normalized factorization: if $G = c\prod(\gamma_jx - \delta_jy)$ with $\abs{\gamma_j}^2 + \abs{\delta_j}^2 = 1$, then $\abs c \le 4\sqrt5\max_i\abs{a_i(G)}$. Indeed $\abs{\gamma_j}^{-1} \le \sqrt2\max(1,\abs{\delta_j/\gamma_j})$, and the Mahler measure is at most the $\ell^2$-norm.

**Proposition.** 
Assume Hypothesis~H. Then for every $\varepsilon > 0$, $\Usk \ll_\varepsilon H_0\abs{\Delta(F)}^{7/24 + \varepsilon} \ll_\varepsilon X^{11/24 + \varepsilon}$.

**Proof.** 
Let $\alpha_1, \dots, \alpha_4$ be the roots of $f$ in its Galois closure, $D := \Delta(F)$, and $M_\infty := \max\abs{\alpha_i - \alpha_j}$. Every complex embedding permutes the roots, so the archimedean part of $h(\alpha^\Delta)$ is $\log M_\infty$. At finite places the twelve differences multiply to $\pm D$, so by the product formula the finite part is at least $-\frac{1}{12}\log\abs D$. Hypothesis~H gives $M_\infty \ll_\varepsilon \abs D^{13/12 + \varepsilon}$.

For a lower bound, factor $F_{\mathrm{sk}} = c\prod L_i$ with unit linear forms $L_i$, so $\abs c \ll H_0$ and $\abs D = \abs c^6\prod_{i<j}d_{ij}^2$ with $d_{ij} \le 1$. With $Y = (s^{-1}x_1, sx_2)$, $Z$ the second column of $\mathrm{diag}(s^{-1},s)\gamma$, and $r_i := \abs{L_i(Y)}$, we have
\[
  \alpha_i = -\frac{L_i(Z)}{L_i(Y)}, \qquad \abs{\alpha_i - \alpha_j} = \frac{d_{ij}}{r_ir_j}, \qquad \abs c\,r_1r_2r_3r_4 = 1.
\]
Order the roots so that $r_1$ is least. Cramer's rule gives $d_{1j}\Usk \le 2r_j$, and multiplying $M_\infty \ge d_{1j}/(r_1r_j)$ over $j = 2,3,4$ yields $M_\infty \ge \abs D^{1/2}\Usk^2/(4\abs c^2)$. Hence $\Usk^2 \ll_\varepsilon H_0^2\abs D^{7/12 + 2\varepsilon}$.

To count the reduced forms we fix the vector and compare each form with one base form taking the value~$1$ there. Two such forms differ by a multiple of the linear form vanishing at the vector, and the quotient is small when the vector is large.

**Lemma.** 
Let $B_0, s_0 > 0$, let $(x_1,x_2)$ be primitive, and put $U := \max(s_0^{-1}\abs{x_1}, s_0\abs{x_2})$, assumed positive. If $F, F_0 \in \Z[x,y]$ are quartic forms with coefficients bounded by $B_0s_0^{2i-4}$ and $F(x_1,x_2) = F_0(x_1,x_2)$, then
\[
  F - F_0 = (x_2x - x_1y)\sum_{j=0}^{3}q_jx^{3-j}y^j, \qquad q_j \in \Z, \qquad \abs{q_j} \le 8B_0s_0^{2j-3}/U.
\]

**Proof.** 
Divisibility in $\Z[x,y]$ follows by completing $(x_1,x_2)$ to $\SL_2(\Z)$. In the rescaled variables $\tilde d_i = d_is_0^{4-2i}$, $\tilde q_j = q_js_0^{3-2j}$, $u_1 = s_0^{-1}x_1$ and $u_2 = s_0x_2$, the coefficients satisfy $\tilde d_i = u_2\tilde q_i - u_1\tilde q_{i-1}$ with $\abs{\tilde d_i} \le 2B_0$. Solve upward from $\tilde q_0 = \tilde d_0/u_2$ if $\abs{u_2} = U$, or downward from $\tilde q_3 = -\tilde d_4/u_1$ otherwise.

**Proposition.** 
Assume Hypothesis~H. The number of $(A,B) \in \Eint(X)$ all of whose integral points have $\abs x > X^{1/2}$ is $O_\varepsilon(X^{5/8 + \varepsilon})$.

**Proof.** 
Without loss of generality $\varepsilon \in (0,1/4]$. Discard $\cT_2(X) \cup \cD(X)$, which has $O(X^{1/2})$ elements. Each remaining curve yields a pair $(F,(x_1,x_2))$ that recovers $(A,B)$ through $I$ and $J$. Since $x_* > X^{1/2}$, (eq:represent) gives $\Usk^4 \gg X^{1/6}$, so $\Usk > 2$ and $x_2 \ne 0$.

Sort the pairs into $O_\varepsilon((\log X)^3)$ dyadic shells $H_0 \in [K,2K)$, $s \in [s_0,2s_0)$ and $\Usk \in [W,2W)$. Here $K \ll X^{1/6}$, $s_0 \ll K^{1/4}$, and $2 \le W \ll_\varepsilon X^{11/24 + \varepsilon}$ by Proposition~(prop:cap). On a shell, the coefficients are bounded by $B_0s_0^{2i-4}$ with $B_0 \asymp K$. There are $O(W^2)$ vectors, since $1 \le \abs{x_2} < 2W/s_0$ and $\abs{x_1} < 4s_0W$, and each vector has $\max(s_0^{-1}\abs{x_1}, s_0\abs{x_2}) \ge W/2$. Fix a vector and a base form $F_0$. By Lemma~(lem:quot), every form of the shell is $F_0 + (x_2x - x_1y)\sum q_jx^{3-j}y^j$ with $\abs{q_j} \le c_2Ks_0^{2j-3}/W$. Put $\kappa := c_2s_{\min}^{-3}$.

*Regime $W \le \kappa K$.* The vector count times the number of $(q_0,\dots,q_3)$ is
\[
  \ll \frac{K^4}{W^2} + \frac{K^3s_0^3}{W} + K^2s_0^4 + KWs_0^3 + W^2.
\]
Since $X^{1/2} < x_* \ll K^2W^4$, we have $W \gg X^{1/8}K^{-1/2}$, so the first two terms are $\ll X^{7/12}$ and the rest are $\ll X^{1/2}$.

*Regime $W > \kappa K$.* Here the $O(W^2)$ vector count would be fatal: at the cap $W \asymp X^{11/24 + \varepsilon}$ it is $X^{11/12 + 2\varepsilon}$. But now $\abs{q_0} < 1$ and $\abs{q_1} < s_{\min}^2 < 1$, so $q_0 = q_1 = 0$. All forms at a given vector then share $a_0$ and $a_1$, and only $O(K^2s_0^4/W^2 + Ks_0^3/W + 1)$ choices of $(q_2,q_3)$ remain. Count by $(a_0,x_1)$ first, which gives $O(KW/s_0^3)$ choices, and recover $x_2$ as a divisor of $M_0 := a_0x_1^4 - 1$, using $F(x_1,x_2) = 1$. If $M_0 = 0$, then $x_1 = \pm1$, $a_0 = 1$, and the shell contributes $O(Ks_0^3 + W)$. Otherwise $1 \le \abs{M_0} \ll KW^4 \ll_\varepsilon X^{2 + 4\varepsilon} \le X^3$, so $x_2$ is one of $\ll_\varepsilon X^\varepsilon$ divisors. The shell count is therefore
\[
  \ll_\varepsilon X^\varepsilon\frac{KW}{s_0^3}\Bigl(\frac{K^2s_0^4}{W^2} + \frac{Ks_0^3}{W} + 1\Bigr) \ll X^\varepsilon(K^2s_0 + KW) \ll_\varepsilon X^{5/8 + 2\varepsilon}.
\]
Summing over the $O_\varepsilon((\log X)^3)$ shells completes the proof.

## Proof of Theorem~(thm:main
)

The constants are finite and positive by Lemma~(lem:const). Let $X \ge 10^{36}$, $R = 8X^{1/210}$, $U_0 = RX^{1/6}$ and $\delta_0 := 1/432$. At this $R$, every error term in Propositions~(prop:pairs), (prop:col) and~(prop:noncol) is $O(X^{2/3 - \delta_0})$. Indeed $R^{-1/2}X^{2/3}\log X = O(X^{2/3 - 1/420}\log X)$ and $R^{7/2}X^{7/12} = O(X^{3/5})$. For Proposition~(prop:noncol) take $\varepsilon = 1/30240$; then $\frac{31}{48} + \frac{31}{1680} + \frac{211}{210}\varepsilon < \frac23 - \frac{1}{432}$.

By Lemma~(lem:bridge), Lemma~(lem:basic) and $c_{2,0} - \ccol = -c_3^*$,
\begin{align*}
  S_+(X;U_0) - \#\Eint^{\le U_0}(X) &= M_+(X;U_0) - \Mcol(X;U_0) + O(X^{2/3 - \delta_0})\\
  &= c_2^*X^{2/3}\log X - c_3^*X^{2/3} + O(X^{2/3 - \delta_0}).
\end{align*}
Lemma~(lem:deficit) with $(W_0,W) = (U_0,W_1)$ and Proposition~(prop:pinch) transfer this deficit to $W_1$ with the same error. Subtracting from Proposition~(prop:first) gives
\[
  \#\Eint^{\le W_1}(X) = \cS X^{3/4} - c_2^*X^{2/3}\log X + c_3^*X^{2/3} + O(X^{2/3 - \delta_0}).
\]
The remaining curves have all integral points beyond $W_1$. Lemma~(lem:mid) and Proposition~(prop:deep) with $\varepsilon = 1/64$ bound them by $O(X^{2/3 - 1/300} + X^{41/64})$, which proves (eq:main). Dividing by $\#\cE(X) = 4X^{5/6}(1 + O(X^{-1/3}))$ gives (eq:density). Since $c_2^* > 0$, (eq:main) implies $\#\Eint(X) < \cS X^{3/4}$ for large $X$ and the uniform bound for all $X \ge 1$.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Claude Opus 5.5, Gemini 4 Neon, and Gemini Helium did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof that $\Eint(X)$ is finite and $\#\Eint(X) \le CX^{3/4}$ for all real $X \ge 1$ is archived at <https://doi.org/10.5281/zenodo.25552531>. It is conditional: the checked theorem takes as an explicit hypothesis the proposition `SharpMordellLineHeight`, which restates the `LineHeightWith` component of `Alpoge.SharpMordellConjecture.statement` \cite{Alp26}, and the Lean checker permits only the axioms `propext`, `Quot.sound` and `Classical.choice`. This hypothesis is broader than Hypothesis~H: it covers all degrees and number fields, and the Lean proof applies it to separable quartics over $\Q$ without assuming irreducibility, so the check does not show that Hypothesis~H alone suffices. The Lean proof follows Sections~(sec:first) and~(sec:deep) with cruder counts, and gives a uniform form of the upper bound in \cite[Theorem~D]{Le26}. The three-term asymptotic (eq:main), including the constants $\cS$, $c_2^*$, $c_3^*$ and the error term $O(X^{2/3 - 1/432})$, is proved in prose only. The formalization is independently verified and registered in the Palomar Registry (`PALOMAR-2026-12-24-000253`, <https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000253&version=1>).

## References

- **[Alp14]** L.~Alp\"oge, *The average number of integral points on elliptic curves is bounded*, [arXiv:1412.1047](https://arxiv.org/abs/1412.1047), 2014.

- **[Alp26]** L.~Alp\"oge, Anonymous, and Claude, *Formal proofs of $41$ statements in arithmetic geometry and number theory*, statements announced 7 December 2026, proofs released 12 December 2026, <https://alpo.ge/>; verification report and mirror by A.~V.~Sutherland at <https://math.mit.edu/~drew/alpoge-anon-claude/>.

- **[AH18]** L.~Alp\"oge and W.~Ho, *The second moment of the number of integral points on elliptic curves is bounded*, [arXiv:1807.03761](https://arxiv.org/abs/1807.03761), 2018.

- **[Lan05]** E.~Landau, *Sur quelques th\'eor\`emes de M.~Petrovitch relatifs aux z\'eros des fonctions analytiques*, Bull. Soc. Math. France **33** (1905), 251--261.

- **[Le26]** L.~V.~H.~Le, *Binary and monogenic quartic fields ordered by discriminant: density zero, the $X^{5/6*$ and $X^{3/4}$ laws, and integral points on elliptic curves}, 2026, <https://doi.org/10.5281/zenodo.25541027>.

- **[Sil86]** J.~H.~Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics **106**, Springer, New York, 1986.

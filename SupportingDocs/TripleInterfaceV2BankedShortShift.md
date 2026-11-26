# Triple Interface V2: pooled bank and separated short shifts

Status: an upstream replacement with a proved quantitative application on a
restricted Type-II family. This is not a replacement Goldbach endgame. The
continuous calculation below is a paper proof; the accompanying Lean module
checks the finite arithmetic and geometric steps.

## What changes

In *Goldbach Over*, Theorem 4.20 derives a maximum over arc subsets from
orthogonality, and Proposition 4.21 identifies energy on a whole arc with
the squared coefficient of one probe. Neither holds on unrestricted
inputs. A single orthogonal detector can capture all the probe energy; on
one arc there are nonzero functions orthogonal to its probe. Sections 5-6
then budget a uniform, coefficient-independent short-shift saving. The
following replacement works with full-window integrals from the outset.
It proves a pooled bound for every finite input with an explicit near
ledger, and a stronger, diagonal-relative bound on a provably separated
product family.

## 1. TFA: export the actual window and coefficient family

Write `e(x) = exp(2*pi*i*x)`. Let `P` be a nonempty finite set of primes
in `[Q,2Q]`, with `Q >= 2`. For `H >= 2`, let `w_H` be the periodic
tent `(1-H*|x|)_+` on `[-1/2,1/2]`. Use one translated copy at every
`a/q` with `q in P, 1 <= a < q`. The arcs are disjoint if
`H > 2*max(P)^2`, by separation of distinct reduced fractions. This
condition is enough, not necessary, and holds eventually at
`Q = H^gamma` for any fixed `gamma < 1/2`.

Choose equal total weight per denominator, and equal weight per numerator
within that denominator. The positive average mask is

\[
w(\xi)=\frac1{|P|}\sum_{q\in P}\frac1{q-1}
   \sum_{a=1}^{q-1}w_H(\xi-a/q),\qquad \int_{\mathbb T}w=1/H.
\]

For finite coefficient families `c,d` on the integers, put
`F_c(x)=sum_k c_k e(kx)`, and export the actual quadratic/bilinear form
`B(c,d)=H*integral w F_c conjugate(F_d)`. This is a normalized pooled
energy when `c=d`, not the integral against the sharp indicator of the
union of the arcs. The tent and its fixed normalization are part of the
contract. The omitted principal arc is not silently assigned zero energy.

Multiplying `w_H` by `H` gives the periodic convolution of two copies of
`H*1_{[-1/(2H),1/(2H)]}`, each of mass one. Integrating a character over
that box yields the exact normalized Fourier multiplier
`K_H(t) = (sin(pi*t/H)/(pi*t/H))^2`, with `K_H(0)=1` and
`0 <= K_H(t) <= min(1,H^2/(pi^2*t^2))` for `t != 0`. For the translated
tent the multiplier at shift `t` picks up `e(at/q)` under the convention
of integration against `e(t*xi)`. No moment-null condition is claimed for
a positive window; its zero shift is carried exactly.

## 2. AO: attenuate shifts, not arbitrary arc energies

Define the signed shift correlation
`A_cd(t)=sum_{k-l=t} c_k conjugate(d_l)` and
`lambda(t)=mean_{q in P} (sum_{a=1}^{q-1} e(at/q))/(q-1)`.
Expanding the finite polynomials inside the integral gives, on the same
coefficients and mask,

\[
B(c,d)=A_{cd}(0)+\sum_{t\ne0}K_H(t)\lambda(t)A_{cd}(t).
\]

The complete numerator sum is `q` if `q | t` and zero otherwise, by the
finite geometric series. Removing the zero numerator gives the normalized
response `1` if `q | t`, and `-1/(q-1)` otherwise. In particular
`lambda(0)=1` and `|lambda(t)|<=1`. Distinct primes dividing a nonzero
shift have product dividing `|t|`. Thus if `1 <= |t| <= T < Q^(j+1)`,

\[
|\lambda(t)|\le \beta:=\min\{1,\,1/(Q-1)+j/|P|\}.
\]

This is unconditional and applies even to highly concentrated inputs.
It is an attenuation of the **pooled kernel**, not a statement about
the energy of an individual arc. In the actual ledger it gives

\[
|B(c,d)-A_{cd}(0)|
 \le \beta\sum_{0<|t|\le T}K_H(t)|A_{cd}(t)|
      +\frac{2H^2}{\pi^2 T}\|c\|_2\|d\|_2
\]

for integral `T >= 1`. For the tail, Cauchy-Schwarz gives
`|A_cd(t)| <= ||c||_2 ||d||_2` and `sum_{t>T}1/t^2 <= 1/T`.
One may instead keep the actual far-shift sum with `|lambda(t)|`.
In particular the factor `beta` saves against the absolute near-shift
ledger, not necessarily against the diagonal or a Goldbach main term.
If the entire near-shift sum is large, this contract does not hide it.

## 3. BG: prove a relative saving on an extracted Type-II sector

Select the `k=1` component of the exact long Vaughan sum
`sum_{d*m*k=n} mu(d)*Lambda(m)` with `d,m` above the original cutoffs.
Take the sector

```text
D <= d,m < 2D,      U <= |d-m| <= L,
0 <= U <= L,       L^2 + 4(U+1) <= 4D+1.
```

The balanced-support cut or any other extraction weights may remain.
For each product `n`, **sum the original signed coefficients at equal
products first**, so the output coefficient is precisely
`c_n = sum_{d*m=n in the strip} mu(d)*Lambda(m)*weight(d,m)`.
No coefficient cancellation or norm bound is assumed.

The gap follows from `4*d*m = (d+m)^2 - (d-m)^2`. If two shell sums
`s=d+m` differ, their squares differ by at least `4D+1`; the correction
from the squared differences is at most `L^2`. Within one shell, unequal
`|d-m|` have the same parity and differ by at least two. Their squares
differ by at least `4(U+1)`. Hence distinct retained products are at
distance at least `G=U+1`, and `A_cc(t)=0` for `0<|t|<G`.

Ordering the distinct products gives `|n_i-n_j| >= G*|i-j|`. Use the
tent's quadratic decay and `2|c_i*c_j| <= |c_i|^2+|c_j|^2` on the
off-diagonal. Summing the two tails of `1/j^2` gives the row bound
`2 H^2 / (pi^2 G^2) * (pi^2/6)`. Thus

\[
|B(c,c)-\|c\|_2^2|\le \frac{H^2}{3G^2}\|c\|_2^2.
\]

The same bound holds for each single normalized arc in this sector,
since translating the tent only multiplies each shift by a unit
phase. If `epsilon = H^2/(3G^2) < 1`, a subset of the equal-width
single arcs carries at most `(1+epsilon)/(1-epsilon)` times its
proportional share of their unweighted total. For the differently
weighted pooled bank, use the subset's share of the mask mass instead
of its share of the arc count. This is a restricted replacement of the
old dispersion claim. For the pooled energy the error bound also
acquires the factor `beta` if the product diameter is at most
`T < Q^(j+1)`.

For instance, take `D >= 16`, `L=floor(sqrt(D))`,
`U=ceil(L/2)`. The scale condition holds (using `L^2<=D` and
`4(U+1)<=2L+6<=3D+1`), and the error is at most
`4H^2/(3D)` times the exact product energy. At product scale
`X ~ D^2`, this is an `X^(-1/2)` saving up to the explicit
polylogarithmic factor when `H` is polylogarithmic. It applies to a
growing two-variable strip of the actual signed Type-II decomposition,
not just a single factor pair. The bound makes no claim about how much
of the complete Type-II coefficient the strip represents.

The restriction is essential. In the unrestricted dyadic product box,
`D*(D+2)` and `(D+1)^2` differ by one. For an array with unit
coefficients on those two products only, the relative off-diagonal is
exactly `K_H(1)*mean_{q in P}(1/(q-1))`. For `H >= 2` this is at least
`4/(pi^2*(2Q-1))`. A universal power saving in `X` at polylogarithmic
`Q` is therefore false even for the redesigned bank.

## Handoff to later work

The interface output is the normalized pooled form, its exact zero
shift, and a bound or explicit signed ledger for the remaining shifts.
The zero shift is not a prime-pair main term. For disjoint product
sectors, pooling does not permit adding self-energy estimates alone:
the mixed `B(c_i,c_j)` terms must be included. In particular, the
separated-strip self-energy saving is not a saving for the cross form
with the dense reflected prime input. No complement estimate,
variance-to-pointwise step, or control of the full Vaughan coefficient
is assumed or claimed here. Those must be assessed against the
repaired contract, not imported under the old names.

The finite Lean checks are in
[`BankedShortShift.lean`](../Goldbach/TripleInterface/BankedShortShift.lean)
and [`VaughanAnnulus.lean`](../Goldbach/TripleInterface/VaughanAnnulus.lean).
They cover numerator averaging, the divisor cap, the pooled near-shift
inequality, the product gap, the exact decomposition of the existing
Vaughan coefficient, and vanishing of its selected short-shift terms.

The small regression command

```sh
python3 -B scripts/experiments/check_triple_interface_v2.py
```

checks 274 disjoint arcs with an exact maximum shift response of
`1418383/5274360 < 9/28` for shifts 1 through 8192. Separately, at
`D=4096`, the actual signed strip has 17,228 nonzero products, with
minimum gap 33. At `H=32` this gives the relative off-diagonal cap
`1024/3267`. Direct numerical quadrature on one shell agrees with the
normalized kernel expression to within `1.1e-8` times the diagonal.
The finite checks do not supply the proof of the continuous estimate.

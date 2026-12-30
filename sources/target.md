# Target statement

## Definitions

- u > 1 is a fixed real number, n a positive integer, log_u the logarithm to base u, ln the natural logarithm.
- (X_t)_{t>=0} is the simple symmetric random walk on the integers, X_0 = 0. The asset price is S_t = u^{X_t}; cash earns zero. Investing one unit at date 0 strictly beats investing 1/n at each of the dates 0,...,n-1 exactly when sum_{t=0}^{n-1} u^{-X_t} < n. Put

  p_n = P( sum_{t=0}^{n-1} u^{-X_t} < n ),  b_n = 2^{1-n} binom(n-1, floor((n-1)/2)).

- Y = (Y_t)_{t>=0} is the Markov chain on {0,1,2,...} with Y_0 = 0 that moves from j to j+1 with probability (j+2)/(2j+2) and from j to j-1 with probability j/(2j+2). Y' is an independent copy of Y.
- A(Y) = sum_{t>=0} u^{-Y_t} and Z = A(Y) + u^{-1} A(Y').
- For real s, H_u(s) = E[ ceil( s - log_u Z ) ] - s, where ceil(x) is the least integer >= x.
- For an integer m, Hhat_u(m) = integral_0^1 H_u(s) e^{-2 pi i m s} ds is the m-th Fourier coefficient of H_u.

## Theorem A (the periodic correction is never constant and never analytic)

For **every** real u > 1, H_u is a bounded continuous 1-periodic function, and

  limsup_{m -> +infinity} |Hhat_u(m)|^{1/m} = 1.

Consequently, for every u > 1:

1. Hhat_u(m) is nonzero for infinitely many m. In particular H_u is not constant and is not a trigonometric polynomial, and the fractional part of log_u Z is not uniformly distributed on [0,1).
2. H_u is not a real-analytic function on the real line.
3. The set of limit points of the sequence p_n/b_n - log_u n is the compact interval H_u([0,1]), and this interval has positive length. So p_n/b_n - log_u n does not converge, for any u > 1.
4. There is no real-analytic 1-periodic function T (in particular no constant T) with p_n/b_n = log_u n + T(log_u n) + o(1) as n -> infinity through the integers.

## Theorem B (supporting expansion)

For every real u > 1: Z is almost surely finite, Z > 1, E Z = 2u(u+1)/(u-1)^2, P(Z = x) = 0 for every real x, and as n -> infinity through all integers

  p_n / b_n = log_u n + H_u(log_u n) + o(1).

In particular p_n ~ sqrt(2/pi) log_u(n)/sqrt(n).

## Theorem C (explicit form of the harmonics)

Let u > 1. There are unique entire functions alpha, beta with alpha(0) = 1, beta(0) = 0 and, for all complex z,

  alpha(uz) + alpha(z/u) = 2 e^z alpha(z),
  beta(uz) + beta(z/u) = 2 e^z beta(z) - alpha(uz) + alpha(z/u).

They satisfy alpha(uz) alpha(z) + beta(uz) alpha(z) - beta(z) alpha(uz) = 1 identically, and E e^{-xZ} = 1/(alpha(x) alpha(ux)) for x >= 0. The function

  Per(x) = log_u x + beta(x)/alpha(x) + sum_{k>=0} 1/( alpha(u^k x) alpha(u^{k+1} x) ),  x > 0,

satisfies Per(ux) = Per(x), and for every nonzero integer m, with theta_m = 2 pi m / ln u and Gamma the Euler gamma function,

  integral_0^1 Per(u^w) e^{-2 pi i m w} dw = Gamma(1 - i theta_m) Hhat_u(-m),  Hhat_u(m) = E[ Z^{-i theta_m} ] / (2 pi i m).

## Origin

The question is self-posed; no published conjecture is being quoted.

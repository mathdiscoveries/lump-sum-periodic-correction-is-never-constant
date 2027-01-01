# Proof

Notation is that of `target.md`. Throughout u > 1 is fixed, N = n-1, L = log_u n, P and E refer to the walk X unless stated otherwise, and

q(m) = 2^{-m} binom(m, floor(m/2)), so b_n = q(N).

An empty sum is 0. D = D_N = -min_{0<=t<=N} X_t.

**Plan.** Part I (Sections 1-5) proves Theorem B by splitting the walk at its first minimum. Part II (Sections 6-10) is the main argument and proves Theorems C and A. There the Laplace transform of Z is expressed through a solution alpha of a linear second-order u-difference equation. A second solution, containing a logarithm, turns the sum of the Laplace transform over a geometric progression into a telescoping sum. The resulting log-periodic function Per is a gamma-smoothed copy of H_u. If the harmonics of H_u decayed exponentially, Per would continue analytically to a sector larger than the right half-plane. A Phragmen-Lindelof argument then makes the decaying solution of the equation decay on the imaginary axis too, where a constant Wronskian forbids it.

# Part I. The expansion

## 1. Facts about the simple walk

**(1.1)** For 0 <= d <= m, P(D_m = d) = 2^{-m} binom(m, floor((m+d+1)/2)). Hence P(D_m = d) <= q(m), P(D_m = 0) = q(m), and P(D_m = d)/q(m) -> 1 as m -> infinity for fixed d.

*Proof.* By symmetry and the reflection principle, P(D_m >= d) = P(X_m >= d) + P(X_m > d), so P(D_m = d) = P(X_m = d) + P(X_m = d+1). Exactly one of d, d+1 has the parity of m, and this gives the formula. The central binomial coefficient is the largest. For fixed d the ratio is a product of a bounded number of factors tending to 1. QED

So q(m) is the probability that X stays >= 0 for m steps; in particular q is nonincreasing.

**(1.2)** For m >= 0, 1/sqrt(2(m+1)) <= q(m) <= 1/sqrt(m+1). Also q(m-1)/q(m) -> 1.

*Proof.* Let c_k = q(2k); then q(2k-1) = c_k for k >= 1, and c_k/c_{k-1} = (2k-1)/(2k), which gives the last claim. The sequence (2k+1)c_k^2 is nonincreasing, since (2k+1)(2k-1) < 4k^2, and it equals 1 at k = 0; so c_k <= (2k+1)^{-1/2}, which gives the upper bound for m = 2k and for m = 2k-1. The sequence 4k c_k^2 is increasing for k >= 1, since (2k-1)^2 > 4k(k-1), and it equals 1 at k = 1; so c_k >= (4k)^{-1/2} for k >= 1. This gives the lower bound for m = 2k-1 and for m = 2k >= 2; for m = 0 it is trivial. QED

**(1.3)** For j >= 0 let q_j(m) be the probability that the walk started at j stays >= 0 for m steps. Then q_j(m) = P(D_m <= j) <= (j+1) q(m), and q_j(m)/q(m) -> j+1 as m -> infinity, by (1.1).

**Loops.** A *loop* is a finite path g = (g_0,...,g_l), l >= 0, with steps +1 or -1, g_0 = g_l = 0 and all g_i >= 0; write |g| = l and w(g) = sum_{i=0}^{l} u^{-g_i}. The simple walk hits level 1 almost surely. Up to that time its path is the reflection -g of a loop followed by an up-step, which has probability 2^{-|g|-1}. Hence

**(1.4)** P(g) = 2^{-|g|-1} is a probability distribution on loops.

Call it the *loop law*, and let B = w(g) under it. The trivial loop has probability 1/2 and w = 1; every other loop has w > 1.

**(1.5)** E B = 2u/(u-1).

*Proof.* B is the sum over i >= 0 of u^{-i} times the number of visits to -i, before hitting 1, of a simple walk from 0. By gambler's ruin -i is reached before 1 with probability 1/(i+1). From -i, the walk hits 1 before returning to -i with probability (1/2)(1/(i+1)). So the mean number of visits is (1/(i+1)) * 2(i+1) = 2, and E B = 2 sum_i u^{-i}. QED

## 2. Splitting at the first minimum

Let S be a simple walk from 0, T_d its hitting time of d >= 0 (T_0 = 0), and f_d(k) = P(T_d = k). For 0 <= i < d the piece of S on [T_i, T_{i+1}) has the form i - g^{(i)}, and by the strong Markov property g^{(0)},...,g^{(d-1)} are independent with the loop law. Put

Lambda_d = sum_{t<T_d} u^{-(d-S_t)} = sum_{i=0}^{d-1} u^{-(d-i)} w(g^{(i)}).

Since the loops are i.i.d., reversing the index gives

**(2.0)** Lambda_d has the law of u^{-1} sum_{j=0}^{d-1} u^{-j} B'_j, with B'_0, B'_1,... independent copies of B.

For m >= 0 let W^{(m)} be the simple walk of length m from 0 conditioned to stay >= 0, and A^{(m)} = sum_{t=0}^{m} u^{-W^{(m)}_t}. Take the family (W^{(m)})_m independent of S.

Let tau be the first time X attains its minimum -d over [0,N]. Before tau, -X is a path hitting d for the first time at tau; after tau, X + d is a nonnegative path from 0 of length N - tau. All such pairs occur, each with probability 2^{-N}. On this event

sum_{t=0}^{N} u^{-X_t} = u^d ( Lambda + A ),

where Lambda is the functional Lambda_d of the first part and A = sum u^{-(X+d)} over the second part. As u^d(Lambda + A) < n iff Lambda + A < u^{L-d}, we get for every d >= 0

**(2.1)** P(D = d, sum_{t=0}^{N} u^{-X_t} < n) = sum_{k=0}^{N} f_d(k) q(N-k) P( Lambda_d + A^{(N-k)} < u^{L-d} | T_d = k ).

(Terms with f_d(k) = 0 are read as 0.) Without the win condition the same splitting gives

**(2.2)** sum_{k=0}^{N} f_d(k) q(N-k) = P(D = d) <= q(N).

**(2.3)** P(T_d > m) = P(D_m < d) <= d q(m), by symmetry and (1.1).

Define

R_d = P(D = d, sum_{t=0}^{N} u^{-X_t} < n)/b_n,  G_{N,d}(x) = P( T_d <= N, Lambda_d + A^{(N-T_d)} < x ).

**(2.4)** 0 <= R_d - G_{N,d}(u^{L-d}) <= P(T_d > N) <= d b_n, and R_d <= 1.

*Proof.* Because q is nonincreasing, q(N-k)/q(N) >= 1. By (2.1) the difference is a sum of terms f_d(k)(q(N-k)/q(N) - 1) times a probability, so it is >= 0 and at most sum_{k<=N} f_d(k)(q(N-k)/q(N) - 1) <= 1 - P(T_d <= N), by (2.2). The rest is (2.3) and (1.1). QED

Finally the term t = tau alone shows sum_t u^{-X_t} >= u^D, so a win forces D < L. Therefore

**(2.5)** p_n / b_n = sum_{0 <= d < L} R_d.

## 3. The limit variable

**(3.1)** *The law of A(Y) is that of sum_{j>=0} u^{-j} B_j with B_0, B_1,... independent copies of B. More precisely, Y is transient, and its successive blocks g_j + j end at the last visit to j. The block g_0 starts at time zero. For j >= 1 the block g_j + j starts on the step immediately after the last visit to j-1. The loops g_j are independent with the loop law.*

*Proof.* The function h(j) = j+1 satisfies h(j) = (h(j+1) + h(j-1))/2 for j >= 0 with h(-1) = 0, and the transition probabilities of Y are h(j±1)/(2h(j)). So a path of l steps in {0,1,...} from i to j has Y-probability 2^{-l} h(j)/h(i). The simple walk from r+1 hits r almost surely, so P_{r+1}(Y hits r) = h(r)/h(r+1) = (r+1)/(r+2), and Y started from r+1 never hits r with probability 1/(r+2).

Fix r >= 0 and loops g_0,...,g_r. Consider the event that Y follows g_0, steps up, follows 1 + g_1, steps up, ..., follows r + g_r, steps up to r+1, and never returns to r. Its probability is

**(3.2)** 2^{-(|g_0|+1) - ... - (|g_r|+1)} (r+2) * 1/(r+2) = product_{j=0}^{r} 2^{-|g_j|-1}.

These events are disjoint for different (g_0,...,g_r), because on each of them g_0,...,g_r are the pieces at the last exits from 0,...,r. Their probabilities sum to 1 by (1.4). So almost surely every level is left for ever, the pieces are defined, and they are independent with the loop law. The piece at level j contributes u^{-j} w(g_j) to A(Y), and the pieces exhaust all times. QED

**(3.3)** By (1.5), E A(Y) = (2u/(u-1)) * (u/(u-1)) = 2u^2/(u-1)^2, so E Z = (1+1/u) E A(Y) = 2u(u+1)/(u-1)^2 and Z is finite a.s. Also Z >= 1 + 1/u > 1.

**(3.4)** *Z has no atoms.*

*Proof.* Z = A(Y) + u^{-1}A(Y') with independent summands, so it suffices that A = sum_j u^{-j} B_j has none. Let b = 2 + 1/u = w(0,1,0). Then P(B = 1) >= 1/8 and P(B = b) >= 1/8. So we may realise the B_j independently as follows: with probability 1/4 the index j is *marked* and B_j = 1 + (b-1) e_j with e_j a fair bit; with probability 3/4, B_j is drawn from the remaining (normalised) law. Condition on the marks and on all unmarked B_j. Almost surely there are infinitely many marked indices. For any k, take the first k marked indices and condition on all other bits too. Then A = c + sum of c_i e_i over these k indices, with all c_i > 0. The sets {i : e_i = 1} for which this sum takes a prescribed value form an antichain, since the c_i are positive. By Sperner's theorem there are at most binom(k, floor(k/2)) of them, so the conditional probability of A = x is at most q(k) <= (k+1)^{-1/2}. Let k -> infinity. QED

**Properties of H_u.** Let zeta = log_u Z > 0, and F(x) = P(Z < x) = P(Z <= x), a continuous function. As 0 < zeta <= Z/ln u, E zeta < infinity, so H_u is well defined, and |H_u(s)| <= 1 + E zeta. Clearly H_u(s+1) = H_u(s). If s' -> s, then ceil(s'-zeta) -> ceil(s-zeta) unless s - zeta is an integer, an event of probability 0; by dominated convergence H_u is continuous. As the integral over s in [0,1] of ceil(s-z) - (s-z) is 1/2 for every real z, Fubini's theorem gives that the integral of H_u over [0,1] is 1/2 - E zeta. Together with (3.3) and (3.4) this proves every assertion of Theorem B except the expansion, and the first assertion of Theorem A.

## 4. The conditioned walk

Let kappa = sum_{j>=0} (j+1)^2 u^{-j} < infinity.

**(4.1)** For 0 <= t <= m and j >= 0, P(W^{(m)}_t = j) <= 2 (j+1)^2 (t+1)^{-3/2} q(m-t)/q(m).

*Proof.* By the Markov property P(W^{(m)}_t = j) = P(X_t = j, X >= 0 on [0,t]) q_j(m-t)/q(m). For t - j even, j <= t, the ballot theorem gives

P(X_t = j, X >= 0 on [0,t]) = ((j+1)/(t+1)) 2^{-t} binom(t+1, (t-j)/2) <= 2 ((j+1)/(t+1)) q(t+1) <= 2 (j+1)(t+1)^{-3/2},

and otherwise the probability is 0. Now use (1.3). QED

**(4.2)** For 1 <= T <= m, E sum_{t=T}^{m} u^{-W^{(m)}_t} <= 2 kappa ( 4 T^{-1/2} + 8 (m+1)^{-1/2} ). Consequently E A^{(m)} <= 1 + 24 kappa for all m >= 0.

*Proof.* Multiply (4.1) by u^{-j} and sum over j: the left side is at most 2 kappa sum_{t=T}^{m} (t+1)^{-3/2} q(m-t)/q(m). By (1.2), q(m-t)/q(m) <= sqrt(2(m+1)/(m-t+1)). For t <= m/2 this is at most 2, and 2 sum_{t>=T} (t+1)^{-3/2} <= 4 T^{-1/2}. For t > m/2, (t+1)^{-3/2} <= 2^{3/2}(m+1)^{-3/2}, and sum_{t<=m} (m-t+1)^{-1/2} <= 2 (m+1)^{1/2}; the product is at most 2^{3/2} * 2^{1/2} * 2 (m+1)^{-1/2} = 8 (m+1)^{-1/2}. For the last claim take T = 1 and add the term t = 0. QED

**(4.3)** *For bounded phi with |phi| <= 1 and Lipschitz constant <= 1, let a_m(y) = E phi(y + A^{(m)}) and a(y) = E phi(y + A(Y)). Then sup_y |a_m(y) - a(y)| -> 0 as m -> infinity.*

*Proof.* Fix T >= 1 and let m > T. A nonnegative path of T steps from 0 ending at j is the initial piece of W^{(m)} with probability 2^{-T} q_j(m-T)/q(m), which tends to 2^{-T}(j+1) by (1.2) and (1.3). This is the probability that it is the initial piece of Y (proof of (3.1)). There are finitely many such paths, so the laws of (W^{(m)}_t)_{t<T} and (Y_t)_{t<T} have total variation distance v_m -> 0. Replacing each infinite or length-m sum by its part with t < T changes phi by at most the omitted part. Hence

sup_y |a_m(y) - a(y)| <= 2 v_m + E sum_{t=T}^{m} u^{-W^{(m)}_t} + E sum_{t>=T} u^{-Y_t}.

Let m -> infinity and then T -> infinity, using (4.2) and E A(Y) < infinity. QED

**(4.4)** *Let N -> infinity and d = d(N) -> infinity with d q(N) -> 0. Then sup_x |G_{N,d}(x) - F(x)| -> 0.*

*Proof.* Let phi be as in (4.3), and M = floor(N/2). By (2.3) and (1.2), P(T_d > M) <= d q(M) <= d (M+1)^{-1/2} <= d (2/(N+1))^{1/2} <= 2 d q(N) -> 0. On {T_d <= M} we have N - T_d >= M. As the W^{(m)} are independent of S,

| E[ 1{T_d <= N} phi(Lambda_d + A^{(N-T_d)}) ] - E a(Lambda_d) | <= sup_{m>=M} sup_y |a_m(y) - a(y)| + 2 P(T_d > M) -> 0.

By (2.0), Lambda_d has the law of a partial sum of the a.s. convergent series Lambda = u^{-1} sum_{j>=0} u^{-j} B'_j, so E a(Lambda_d) -> E a(Lambda). By (3.1), Lambda has the law of u^{-1}A(Y'), so E a(Lambda) = E phi(Z). Thus the sub-probability laws with distribution functions G_{N,d} converge weakly to the law of Z, with total mass P(T_d <= N) -> 1. As F is continuous by (3.4), Polya's theorem makes the convergence of distribution functions uniform in x. QED

No information about how n sits relative to powers of u is used: the supremum over x in (4.4) covers every threshold, and (3.4) removes any effect of ties at the rounding boundary.

## 5. Proof of the expansion

For real y, ceil(y) = #{d >= 0 : d < y} - #{i >= 1 : y <= -i} (d, i integers). Apply this to y = L - zeta and take expectations; {d < L - zeta} = {Z < u^{L-d}}, and this is empty for d >= L because Z > 1. Hence

**(5.1)** L + H_u(L) = sum_{0<=d<L} F(u^{L-d}) - sum_{i>=1} P(Z >= u^{L+i}), and the last sum is at most E Z * u^{-L}/(u-1) -> 0.

By (2.5) it remains to show that sum_{0<=d<L} |R_d - F(u^{L-d})| -> 0.

Let C = E Z + 2u/(u-1)^2 + 1 + 24 kappa. By (2.0) and (1.5), E Lambda_d <= u^{-1} (2u/(u-1)) (u/(u-1)) = 2u/(u-1)^2. Fix an integer K >= 1.

*Depths 0 <= d <= L - K.* By (2.4), (2.3), Markov's inequality and (4.2),

1 >= R_d >= G_{N,d}(u^{L-d}) >= P(T_d <= N) - P(T_d <= N, Lambda_d + A^{(N-T_d)} >= u^{L-d}) >= 1 - d b_n - C u^{-(L-d)}.

Also 1 >= F(u^{L-d}) >= 1 - C u^{-(L-d)}. So |R_d - F(u^{L-d})| <= d b_n + C u^{-(L-d)}, and

**(5.2)** sum_{0<=d<=L-K} |R_d - F(u^{L-d})| <= L(L+1) b_n + C u^{-K}/(1 - 1/u).

*Depths L - K < d < L.* There are at most K of them, each tends to infinity with n, and d b_n <= L b_n -> 0 by (1.2). By (2.4) and (4.4),

|R_d - F(u^{L-d})| <= d b_n + sup_x |G_{N,d}(x) - F(x)| -> 0,

uniformly over these d (apply (4.4) to the maximising d for each n). So their total contribution tends to 0 for fixed K.

Hence limsup_n sum_{0<=d<L} |R_d - F(u^{L-d})| <= C u^{-K}/(1-1/u) for every K, and so the limit is 0. With (2.5) and (5.1),

p_n/b_n = log_u n + H_u(log_u n) + o(1)

along all integers n. Since H_u is bounded and b_n ~ sqrt(2/(pi n)) by Stirling's formula, p_n ~ sqrt(2/pi) log_u(n)/sqrt(n). This completes the proof of Theorem B. QED

# Part II. The correction fails global real analyticity for every fixed u > 1

In this part z is a complex variable, x > 0 is real, and lg z = log_u|z| + i arg(z)/ln u with -pi < arg z < pi. Put zeta = log_u Z as in Section 3.

## 6. Two solutions of a u-difference equation

Consider

**(6.1)** f(uz) + f(z/u) = 2 e^z f(z).

**(6.2)** *There is a unique entire alpha with alpha(0) = 1 solving (6.1). Its Taylor coefficients are positive.*

*Proof.* For a power series sum a_n z^n with a_0 = 1, (6.1) says c_n a_n = 2 sum_{k=1}^{n} a_{n-k}/k! for n >= 1, where c_n = u^n + u^{-n} - 2 > 0 (for n = 0 it is trivial). So the a_n exist, are unique and positive. As c_n >= c_1, induction shows that a_n is at most the n-th coefficient of 1/(1 - (2/c_1)(e^z - 1)), so the series converges in some disc |z| < r. If alpha is analytic in |z| < r and satisfies (6.1) for |z| < r/u, then alpha(z) = 2e^{z/u} alpha(z/u) - alpha(z/u^2) extends it analytically to |z| < ur, with (6.1) valid for |z| < r. Iterate. QED

**(6.3)** *There is a unique entire beta with beta(0) = 0 and*

beta(uz) + beta(z/u) = 2e^z beta(z) - alpha(uz) + alpha(z/u).

*Proof.* For beta = sum_{n>=1} d_n z^n the equation says c_n d_n = 2 sum_{k=1}^{n-1} d_{n-k}/k! - a_n (u^n - u^{-n}) for n >= 1. So the d_n exist and are unique. Since (u^n - u^{-n})/c_n = coth(n ln(u)/2) <= C := coth(ln(u)/2), |d_n| is at most the n-th coefficient of the series V with V = (2/c_1)(e^z - 1)V + C (1/(1 - (2/c_1)(e^z - 1)) - 1), which has positive radius of convergence. Extend to all z by the functional equation as in (6.2). QED

Put eta(z) = lg(z) alpha(z) + beta(z) on the plane cut along (-infinity, 0]. As lg(uz) = lg(z) + 1 and lg(z/u) = lg(z) - 1, (6.2) and (6.3) give that eta satisfies (6.1).

**(6.4)** (Wronskian.) *eta(uz) alpha(z) - eta(z) alpha(uz) = 1 on the cut plane. Equivalently alpha(uz)alpha(z) + beta(uz)alpha(z) - beta(z)alpha(uz) = 1 for all z.*

*Proof.* Let f_1, f_2 solve (6.1) and w(z) = f_1(uz)f_2(z) - f_1(z)f_2(uz). Substituting f_i(uz) = 2e^z f_i(z) - f_i(z/u) gives w(z) = f_1(z)f_2(z/u) - f_1(z/u)f_2(z) = w(z/u). For f_1 = eta, f_2 = alpha the terms with lg cancel and w(z) = alpha(uz)alpha(z) + beta(uz)alpha(z) - beta(z)alpha(uz). This is entire, equals 1 at z = 0, and w(z) = w(u^{-k}z) -> w(0) = 1. QED

## 7. The Laplace transform of Z

**(7.1)** *For x >= 0: E e^{-xA(Y)} = 1/alpha(ux), and E e^{-xZ} = 1/(alpha(x)alpha(ux)).*

*Proof.* Let B = w(g) under the loop law (1.4) and phi(x) = E e^{-xB}. A loop g is a concatenation of k >= 0 excursions, each consisting of an up-step, a loop g_i shifted up by 1, and a down-step. Its probability is 2^{-|g|-1} = 2^{-k-1} product_i 2^{-|g_i|-1}, because |g| = sum_i (|g_i| + 2). Thus k has law 2^{-k-1} and, given k, the g_i are independent with the loop law. Moreover w(g) = 1 + sum_i (1 + u^{-1}w(g_i)). Therefore

phi(x) = (e^{-x}/2) sum_{k>=0} ( e^{-x} phi(x/u)/2 )^k = 1/(2e^x - phi(x/u)).

Let r(x) = alpha(x)/alpha(ux) for x >= 0. By (6.2) alpha is positive and nondecreasing there, so 0 < r <= 1; also 0 < phi <= 1. Dividing (6.1) by alpha(x) gives 1/r(x) = 2e^x - r(x/u), the same recursion. Hence |phi(x) - r(x)| = phi(x) r(x) |phi(x/u) - r(x/u)| <= |phi(x/u) - r(x/u)| <= ... <= |phi(u^{-k}x) - r(u^{-k}x)| -> 0, since both functions are continuous at 0 with value 1. So phi = r. By (3.1), A(Y) has the law of sum_j u^{-j}B_j, so

E e^{-xA(Y)} = lim_J product_{j=0}^{J} alpha(u^{-j}x)/alpha(u^{1-j}x) = lim_J alpha(u^{-J}x)/alpha(ux) = 1/alpha(ux).

Finally E e^{-xZ} = E e^{-xA(Y)} E e^{-(x/u)A(Y)}. QED

Write Lap(x) = E e^{-xZ} = 1/(alpha(x)alpha(ux)). Since A(Y) >= 1 and Z >= 1,

**(7.2)** alpha(ux) >= e^x and Lap(x) <= e^{-x} for x >= 0.

## 8. The log-periodic function Per

For x > 0 let Per(x) = lg x + beta(x)/alpha(x) + sum_{k>=0} Lap(u^k x). The series converges locally uniformly by (7.2), so Per is continuous. Dividing (6.4) by alpha(x)alpha(ux) gives

**(8.1)** Lap(x) = 1 + beta(ux)/alpha(ux) - beta(x)/alpha(x),

and hence Per(ux) - Per(x) = 1 + beta(ux)/alpha(ux) - beta(x)/alpha(x) - Lap(x) = 0.

**(8.2)** *Let Eps be a standard exponential variable independent of Z and eps = log_u Eps. Then Per(x) = E eps + E H_u(eps - lg x) for x > 0.*

*Proof.* Lap(y) = P(Eps > yZ). So for an integer K >= 1, sum_{k>=-K} Lap(u^k x) is the expected number of integers k >= -K with k < y_0, where y_0 = eps - lg x - zeta. That number is max(0, ceil(y_0) + K). As eps and zeta are integrable, dominated convergence gives

sum_{k>=-K} Lap(u^k x) - K = E max(-K, ceil(y_0)) -> E ceil(y_0)  (K -> infinity).

On the other hand, by periodicity Per(x) = Per(u^{-K}x) = lg x - K + (beta/alpha)(u^{-K}x) + sum_{k>=-K} Lap(u^k x), and (beta/alpha)(u^{-K}x) -> 0. So Per(x) = lg x + E ceil(y_0). Conditioning on eps and using E ceil(s - zeta) = s + H_u(s) gives the claim. QED

**(8.3)** *Let theta_m = 2 pi m/ln u. For every integer m != 0,*

Perhat(m) := integral_0^1 Per(u^w) e^{-2 pi i m w} dw = Gamma(1 - i theta_m) Hhat_u(-m),  Hhat_u(m) = E[Z^{-i theta_m}]/(2 pi i m).

*Proof.* By (8.2), Fubini's theorem (H_u is bounded) and the substitution s = eps - w, Perhat(m) = E[ e^{-2 pi i m eps} ] * integral_0^1 H_u(s) e^{2 pi i m s} ds, and E e^{-2 pi i m eps} = E Eps^{-i theta_m} = Gamma(1 - i theta_m). For the second formula, integral_0^1 (ceil(s-y) - (s-y)) e^{-2 pi i m s} ds = e^{-2 pi i m y} integral_0^1 (1-t) e^{-2 pi i m t} dt = e^{-2 pi i m y}/(2 pi i m) for real y. Put y = zeta and take expectations. Since H_u(s) = E[ceil(s-zeta) - (s-zeta)] - E zeta, the constant -E zeta contributes nothing at nonzero frequencies. QED

With (6.2)-(6.4) and (7.1) this proves Theorem C.

**(8.4)** Let psi(x) = eta(x) - Per(x)alpha(x) for x > 0. *There is a constant C with |psi(x)| <= C e^{-x} for x >= 1.*

*Proof.* By the definitions of eta and Per, psi(x) = -alpha(x) sum_{k>=0} 1/(alpha(u^k x)alpha(u^{k+1}x)). As alpha is nondecreasing, alpha(x)/alpha(u^k x) <= 1, and alpha(u^{k+1}x) >= exp(u^k x) by (7.2). So |psi(x)| <= sum_{k>=0} exp(-u^k x) <= e^{-x} sum_{k>=0} exp(-(u^k - 1)) for x >= 1. QED

## 9. Growth of solutions in a sector

For 0 < omega < pi let S = S_omega = {z != 0 : 0 <= arg z <= omega}. Let kappa_0 = ln 3/ln u.

**(9.1)** *Let f be continuous on S and satisfy (6.1) there. Then there is C with |f(z)| <= C |z|^{kappa_0} exp(u|z|/(u-1)) for z in S, |z| >= 1. If l is a ray from 0 contained in S and in {Re z <= 0}, then |f(z)| <= C |z|^{kappa_0} for z on l, |z| >= 1. The second bound also holds for f = alpha on every ray in {Re z <= 0}.*

*Proof.* Let M_k be the maximum of |f| over z in S with u^k <= |z| <= u^{k+1}, and M*_k = max(M_k, M_{k-1}). From f(z) = 2e^{z/u}f(z/u) - f(z/u^2) we get M_{k+1} <= 3 exp(u^{k+1}) M*_k, hence M*_{k+1} <= 3 exp(u^{k+1}) M*_k and M*_k <= 3^k exp(u + ... + u^k) M*_0 <= 3^k exp(u^{k+1}/(u-1)) M*_0 for k >= 0. For u^k <= |z| <= u^{k+1} we have 3^k <= |z|^{kappa_0} and u^{k+1} <= u|z|. On l the same argument with maxima over l applies with |e^{z/u}| <= 1, so the exponential factors are absent. QED

## 10. Proof of Theorem A

By Section 3, H_u is bounded, continuous and 1-periodic. By (8.3), |Hhat_u(m)| <= 1/(2 pi m) for m >= 1, so limsup |Hhat_u(m)|^{1/m} <= 1.

Suppose, for a contradiction, that the limsup is less than 1. As H_u is real, |Hhat_u(-m)| = |Hhat_u(m)|. So there are delta in (0, pi/2) and C with |Hhat_u(m)| <= C exp(-2 delta |theta_m|) for all m != 0.

**Step 1: Per continues past the imaginary axis.** For nonzero real t, |Gamma(1 - it)|^2 = pi t/sinh(pi t) <= C(1+|t|) exp(-pi|t|). The quotient extends continuously to 1 at t = 0. By (8.3), for m != 0,

|Perhat(m)| exp( (pi/2 + delta)|theta_m| ) <= C (1+|theta_m|)^{1/2} exp(-delta |theta_m|),

which is summable over m != 0. The remaining coefficient Perhat(0) = integral_0^1 Per(u^w) dw is a single finite number, because Per is continuous, and theta_0 = 0. So w -> Per(u^w) is a continuous 1-periodic function with absolutely summable Fourier coefficients, and it is the sum of its Fourier series: Per(x) = sum_m Perhat(m) exp(i theta_m ln x). With ln z the principal logarithm, the series sum_m Perhat(m) exp(i theta_m ln z) converges uniformly on {z != 0 : |arg z| <= pi/2 + delta}, because |exp(i theta_m ln z)| = exp(-theta_m arg z). It defines an extension of Per, continuous on this closed sector and analytic in its interior, and Per(uz) = Per(z) because exp(i theta_m ln u) = 1.

**Step 2: the decaying solution.** Let omega = pi/2 + delta < pi and S = S_omega. Define psi(z) = eta(z) - Per(z)alpha(z) on S. It is continuous on S, analytic in the interior, agrees with (8.4) on the positive axis, and satisfies (6.1), since eta and alpha do and Per(uz) = Per(z/u) = Per(z). By (6.4) and Per(uz) = Per(z),

**(10.1)** psi(uz)alpha(z) - psi(z)alpha(uz) = 1 for z in S.

**Step 3: decay on the imaginary axis.** Let chi(z) = psi(z) exp(e^{-i delta}z)/(1+z)^{kappa_0} for z in S with |z| >= 1, with the principal power. There |1+z| >= |z| sin(omega): for arg z <= pi/2 clearly |1+z| >= |z|, and for pi/2 <= arg z <= omega, |1+z| >= Im z >= |z| sin(omega).

- On arg z = 0: |exp(e^{-i delta}x)| = exp(x cos delta) <= e^x, so chi is bounded by (8.4).
- On arg z = omega: e^{-i delta}z is purely imaginary, so the exponential has modulus 1. This ray lies in {Re z < 0}, so chi is bounded by (9.1).
- On the arc |z| = 1 in S, chi is bounded by continuity.
- In S, |z| >= 1: |chi(z)| <= C exp(C|z|) by (9.1).

The sector S has opening omega < pi, so functions of order at most 1 are covered by the Phragmen-Lindelof theorem, and chi is bounded on S, |z| >= 1. At z = iy with y >= 1, Re(e^{-i delta} i y) = y sin(delta). Therefore

**(10.2)** |psi(iy)| <= C (1+y)^{kappa_0} exp(-y sin delta), y >= 1.

**Step 4: contradiction.** By (9.1), |alpha(iy)| <= C y^{kappa_0} for y >= 1. Put z = iy in (10.1) and let y -> infinity. By (10.2) the left side tends to 0, while the right side is 1. This contradiction proves limsup |Hhat_u(m)|^{1/m} = 1. QED

**Consequences.**

1. If only finitely many Hhat_u(m) with m >= 1 were nonzero, the limsup would be 0. So infinitely many are nonzero, and H_u is neither constant nor a trigonometric polynomial. If the fractional part of zeta were uniform on [0,1), then E Z^{-i theta_m} = E e^{-2 pi i m zeta} = 0 for all m != 0, contrary to (8.3).
2. A real-analytic 1-periodic function extends, by compactness of [0,1] and periodicity, to a bounded analytic 1-periodic function on a strip |Im s| < 2 epsilon. Shifting the contour of integration to Im s = -epsilon (for m >= 1) bounds its Fourier coefficients by C exp(-2 pi m epsilon), so its limsup is less than 1. Hence H_u is not real-analytic.
3. Since log_u n -> infinity and log_u(n+1) - log_u n -> 0, for every s in [0,1] there are integers n_i -> infinity with log_u n_i -> s modulo 1. By Theorem B, continuity and periodicity, H_u(s) is a limit point of p_n/b_n - log_u n. Conversely every subsequence has a further subsequence along which log_u n converges modulo 1, so every limit point has this form. The set H_u([0,1]) is a compact interval by continuity, and has positive length because H_u is not constant.
4. If T is continuous and 1-periodic with p_n/b_n = log_u n + T(log_u n) + o(1), then by Theorem B, T(log_u n) - H_u(log_u n) -> 0. As in 3, each s is a limit modulo 1 of some log_u n_i, so T(s) = H_u(s). By 2, T is not real-analytic.

This completes the proof. QED

## Remarks

1. *Scope.* The argument is qualitative: no lower bound for the length of H_u([0,1]) and no rate for the o(1) term is given. A small first Fourier coefficient alone gives no upper bound on the length of the image interval. Numerically |Hhat_u(1)| is about 4.0e-4 at u = 2 and 1.8e-6 at u = 1.5.
2. *Why pi/2 is the exact barrier.* For fixed u, (8.3) and the gamma bound in Step 1 give |Perhat(m)| <= C_u |m|^(-1/2) exp(-pi|theta_m|/2) for m != 0, because |Hhat_u(-m)| <= 1/(2 pi |m|). This upper bound implies that Per is real analytic in log x. The proof shows that it has no continuous extension, analytic inside, to a sector |arg z| <= pi/2 + delta that preserves Per(uz) = Per(z).
3. *Relation to earlier work.* Decomposition at the minimum, used in Part I, is a standard tool for exponential functionals of random walks, for example in Xu (arXiv:2201.02975) for a fixed functional.
4. *Computation.* The paper’s `compute.py` checks the split at the first minimum by exact enumeration for u = 2 and 1 <= n <= 8. The numerical Fourier values in remark 1 are illustrative and play no role in the proof.

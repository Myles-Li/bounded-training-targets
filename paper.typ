#set document(title: "How much can a training target reveal about a hidden permutation?")
#let ink = rgb("#162941")
#let tide = rgb("#00695f")
#let dim = rgb("#4b5f71")
#let ui = "Libertinus Serif"
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
  header: context {set text(font: ui, size: 9pt, fill: dim)
    [BOUNDED TRAINING TARGETS #h(1fr) INFORMATION THEORY  /  LEARNING]
    v(4pt); line(length: 100%, stroke: .5pt + rgb("#aeccc8"))},
  footer: context {set text(font: ui, size: 9pt, fill: dim)
    [Research manuscript    /    v1.0.1    /    December 2026 #h(1fr) #counter(page).display("1")]}
)
#set text(font: "Libertinus Serif", size: 12.1pt, fill: ink, lang: "en")
#set par(justify: true, leading: .72em, spacing: 1.05em)
#show heading: set text(font: ui, fill: tide)
#show heading.where(level: 1): set text(size: 18pt)
#show heading.where(level: 2): set text(size: 13pt)
#show link: set text(fill: tide)
#show strong: set text(fill: tide)
#let label(s) = text(font: ui, size: 9.5pt, fill: tide, weight: "bold", tracking: .08em, s)
#let next(s) = {pagebreak(); heading(level: 1, s)}
#let thm(name, body) = block(above: 9pt, below: 9pt, width: 100%, inset: (left: 11pt, right: 7pt, y: 6pt), stroke: (left: 1.5pt+tide), fill: rgb("#f2f8f7"))[*#name* #body]
#let E = math.bb("E")
#let P = math.bb("P")
#let R = math.bb("R")
#let ip(a,b) = $⟨#a, #b⟩$
#let ff = $cal(F)$
#let H = math.op("H")
#let var = math.op("Var")
#let sech = math.op("sech")
#let atanh = math.op("atanh")
#let tr = math.op("tr")
#let card = math.op("card")
#let pp = math.op("Pr")
#let sgn = math.op("sgn")
#let diag = math.op("diag")
#let spanop = math.op("span")
#let log = math.op("log")
#let S = $S_(n)(b)$
#let Q = $Q_(n)(b)$

#label[FINITE LENGTH  /  PERMUTATION LEARNING]
#v(6pt)
#text(size: 24pt, weight: "bold", font: ui)[How much can a training target reveal about a hidden permutation?]
#v(6pt)

Suppose a program sorts rows by price. The new stock flags arrive later. From the sorting rule alone, a learner cannot guess which entries will be in stock. A training log, however, records both the original and the sorted flags. Could predicting a relation between the two columns give the learner much more information about the rule than predicting the sorted flags themselves?

*Abstract.* We study a uniformly sampled balanced sign column and an independent uniform permutation. A training head receives the rule and a message of $b$ bits about the input. The label may encode any function of one input-output pair in a Euclidean unit ball. We measure the reduction in squared error due to the rule, relative to seeing the same message alone.

#thm("Main result.")[
  At the same message budget, optimizing the label can improve on direct output by at most $O(1/n)$, uniformly in $b$. The order is sharp. With one bit and even $n >= 6$, the two optima are $2/(n-1)$ and $1/(n-1)$. For these lengths and $1<=r<n$, an adaptive encoder inspecting $r$ rows cannot beat gain $r/(n-1)$. Sending the values attains the optimum, and an oriented label saves one transmitted bit.
]

We give an exact finite optimization, a comparison with line quantization, and a common finite-length approximation including a logarithmic correction. The proof combines Johnson spectral analysis with a cap estimate for weighted sums conditioned on exact balance. Classical rate-distortion theory predicts the limiting curve for direct reconstruction. The step specific to this question controls arbitrary bounded labels, including labels that vary with every input inside one message cell.

A separate study trains small networks on programs with sorting, swaps and overwrites. Training labels are removed for evaluation. A simple sign symmetry makes some apparent improvements exactly reproducible by sending one more value. Full-input cross-entropy led the nonprivileged methods on average across six seeds. A three-bit comparison reversed under a common learning rate. The theory gives the rule to the predictor. In the experiment the network must learn it.

#v(3pt)
#label[Scope]
#parbreak()
This is a single-record result for a specified source, rule distribution, message restriction and loss. We give proof coverage and replication details at the end.

#next("1    The experiment in probability")
Let $n=2m >= 2$, $Omega = {x in {-1,1}^n : sum_i x_i=0}$, $N=binom(n,m)$.
Draw $X$ uniformly on $Omega$ and a permutation $pi$ uniformly and independently. Write $(pi x)_i=x_(pi(i))$ and $Y=pi X$. Marginally $X$ and $Y$ are independent. An encoder $C=f(X)$ takes at most $M=2^b$ values, for a nonnegative integer $b$. Both $f$ and the label $T: Omega times Omega -> ℝ^D$ are fixed before sampling. We allow any finite $D$ and require $norm(T(x,y))<=1$ for every pair. Neither function receives $pi$, and the encoder cannot inspect $Y$. Define
$ G(f,T) = E norm(E[T ∣ pi,C] - E[T ∣ C])^2, quad S = S_(n)(b) = sup_(f,T) G(f,T). $
Orthogonal projection gives exactly the reduction in optimal squared risk. The baseline subtracts any predictable component available from the message alone. For the direct label $Y/sqrt(n)$ the baseline vanishes and the rule permutes the conditional mean. Thus
$ Q = Q_(n)(b) = max_f E norm(E[X ∣ C])^2 / n. $
The direct problem is also mean-square vector quantization. On a cell $A$, the squared norm of its centroid divided by $n$ equals $1-2 E[d_(H)(X,X') ∣ A]/n$ for two independent draws in the cell. Classical minimum average distance bounds therefore address individual direct cells.

== A finite comparison
Write $V=bold(1)^perp$, $F(x)=max_(j<=M) abs(ip(u_j,x))$ for unit vectors in $V$, and $L=L_(n)(b)=max_(u_1,...,u_M) E F(X)^2/n$. The maximum exists by compactness. The codewords in this problem are lines. Their signs are free.
#thm("Theorem 1.")[For even $n>=4$,
$ max{Q,L-2/(n-1)} <= S <= L+(1-L)/(n-2), $
$ S <= Q_(n)(b+1)+2/(n-1)+1/(n-2). $]
The lower construction uses $C$ to report the maximizing index and multiplies the entire output label by the selected sign. The sign stays on the label side. In this model $b$ limits the number of bits passed to the head. It does not limit computation of the hint or label. The comparator with one extra bit sends that sign too. Section 5 gives a uniform same-budget result. Sections 7 and 8 give sharp small examples and distinguish bits sent from input rows inspected.

#next("2    Exact reduction to finite matrices")
For $x,x' in Omega$ put $t=d_(H)(x,x')/2$ and $rho=ip(x,x')/n=1-2t/m$. Let $P_t$ average over the sphere at distance $t$ in this convention. We use the standard Johnson decomposition [1,2]. On level $k=0,...,m$, of dimension $d_k=binom(n,k)-binom(n,k-1)$ with the invalid binomial zero, the eigenvalue is
$ e_(m,k)(t)=binom(m,t)^(-2) sum_(j=0)^k (-1)^j binom(k,j) binom(m-k,t-j)^2. $
Indeed the distance degree is $binom(m,t)^2$. This is the Eberlein formula of [1, §3] divided by that degree. In particular $e_(m,1)=rho$. Complementation acts by $(-1)^k$. Write $K_(k)(x,x')=e_(m,k)(t)$.

*Normalization.* Take a uniform-measure orthonormal basis $phi_(k,i)$ of each level. The associated projection has kernel $sum_i phi_(k,i)(x) phi_(k,i)(x')$. It is constant on pairs at fixed distance by symmetry. Its diagonal is $d_k$ by averaging. Averaging the second input on a distance sphere shows the kernel equals $d_k K_k$. Thus $Phi_(k)(y)=(phi_(k,i)(y))_i/sqrt(d_k)$ is a unit vector with Gram kernel $K_k$.

#thm("Proposition 2.")[
  For each nonempty cell $A$ of size $s$, maximize
  $ 1/s^2 sum_(k=1)^m tr(K_(k)[A] B_k), quad B_k ⪰ 0, quad sum_(k=1)^m diag(B_k) <= bold(1). $
  The maximum over partitions into at most $M$ cells of the sum of these optima weighted by $s/N$ is exactly $S$.
]
*Proof.* Subtract $E_y T(x,y)$ separately in each row. This leaves the gain unchanged. The remaining row has squared $L^2$ norm at most one, even if some centered values have larger pointwise norm. For each $k>0$, flatten all level-$k$ coefficients of that row, including all target coordinates, into $v_(x,k)$. Their Gram matrices satisfy the displayed constraint by Parseval.

Conditional on $x,x'$, the pair $(pi x,pi x')$ is uniform over pairs at the prescribed distance. Consequently
$ E_pi phi_(k,i)(pi x) phi_(l,j)(pi x') = bold(1)_{k=l,i=j} K_(k)(x,x'). $
To see the contraction, condition on $pi x=y$. The other image is uniform on the sphere about $y$, so the second basis function averages to $e_(m,l)(t) phi_(l,j)(y)$. Now average the product over $y$ and use orthonormality. Expanding the squared conditional mean gives the objective above. In particular the two factors $1/s$ come from independent draws of input rows in the same cell, with one common rule.

#next("3    Why higher levels stay controlled")
Conversely, factor each positive semidefinite matrix as a Gram matrix of vectors $v_(x,k)$, using separate spaces per cell if needed. Use the label
$ T(x,y)=⨁_(k=1)^m v_(x,k) ⊗ Phi_(k)(y). $
Its squared norm is $sum_k norm(v_(x,k))^2<=1$ at every pair. Its row means vanish, and permutation preserves all the feature inner products. It attains the objective. The feasible sets are compact and there are finitely many partitions. This proves Proposition 2. $□$

One may restrict the maximizing partition to unions of antipodal pairs. To see this, optimize jointly over a rule-dependent decoder $g_(j)(pi)$ for each message and the label. For fixed encoder and label the gain is the maximum over such decoders of
$ E[2 ip(g_(C)(pi), T(X,pi X)-E_y T(X,y)) - norm(g_(C)(pi))^2]. $
At fixed decoders the rows optimize separately. The available value at each index is the same for $x$ and $-x$ by replacing $T(x,y)$ by $T(x,-y)$ in the other row. Copy the better assignment and row in each pair. Reoptimizing the decoder cannot decrease the value. This also justifies the representative calculations in Section 8. The paired rows have identical values at each rule, so their conditional average becomes the average over representatives. Conversely any choice on representatives extends by this copying rule.

== A uniform envelope
#thm("Lemma 3.")[For $2<=k<=m$ at every distance,
$ abs(e_(m,k)(t)) <= rho^2 + (1-rho^2)/(2m-2). $]
*Proof.* Set $a=m-t$, $d=t$, $D=a-d$. Level two gives $rho^2-(1-rho^2)/(2m-2)$ by expansion. At the endpoints the absolute value is one. In the interior, Proposition 3.2 of [1] gives
$ m^2 e_(m,k)(d)=a^2 e_(m-1,k-1)(d)-d^2 e_(m-1,k-1)(d-1). $
This also follows by splitting the binomial of order $k$ in the formula above. Put $B(a,d)=(m-1)D^2+2a d$. The claimed bound is $B/(m^2(m-1))$. After the triangle inequality the slack in the induction, cleared of positive denominators, is
$ & B(a,d)(m-1)(m-2)-a^2 B(a-1,d)-d^2 B(a,d-1) \
  & quad = a d ((2m-5)D^2+(m-2)(m-4)). $
It is nonnegative for $m>=4$. At $m=3$ the interior has $D^2=1$, giving zero. This completes the induction. $□$

#next("4    Proof of the finite comparison")
Write $z_x=x/sqrt(n)$ and $lambda_A=lambda_("max") (E[z_X z_X^top ∣ A])$. The operator $frac(K_(1)[A], s)$ has the same nonzero eigenvalues as this second-moment matrix by the Gram identity. For each $x in A$ the average of $rho^2$ over $x' in A$ is at most $lambda_A$ by testing with $z_x$. Lemma 3 bounds every absolute row sum of $frac(K_(k)[A],s)$, $k>=2$, by
$ lambda_A+(1-lambda_A)/(n-2). $
Thus this single number bounds every level's operator norm. Multiplying by the allocated trace and using $sum_k tr(B_k)<=s$ proves the cell bound, including singletons. At level one, taking absolute values entrywise would lose cancellation.

Maximizing $E lambda_A$ over partitions gives $L$. For fixed cells choose principal unit vectors. For fixed directions assign each row to a largest squared projection. Either operation can only improve the common optimization. The affine cell bound therefore yields the upper half of Theorem 1.

== Converting directions back to labels
Fix maximizing directions with a deterministic tie rule. Send the index $C$, take $sigma=sgn(ip(u_C,X))$ with sign positive at zero, and label by $sigma Y/sqrt(n)$. This legal label has gain
$ E norm(E[sigma X ∣ C])^2 / n >= E[(E[F ∣ C])^2]/n >= (E F)^2/n. $
Indeed the projection of $E[sigma X ∣ C]$ on $u_C$ is $E[F ∣ C]$, and the label has mean zero given $C$ since $Y$ is independent of $X$.
Sending $(C,sigma)$ with the direct label gives at least this gain by conditional Jensen. It remains to bound $var(F)$. The function is even, hence orthogonal to level one. By [2, Lemma 3.13] the sum over unordered transpositions of identity minus swap has eigenvalues $k(n-k+1)$. The first remaining nonconstant eigenvalue is $2(n-1)$. Consequently, writing $X^(i j)$ for a swap,
$ 2(n-1) var(F) <= 1/2 E sum_(i<j) (F(X)-F(X^(i j)))^2
   = E sum_(i<j) (F(X)-F(X^(i j)))_+^2. $
Each swap is an involution preserving the law. Fix a single maximizing signed direction $u$ at the original row. Every positive part is bounded by $2 abs(u_i-u_j)$, since the same direction remains available after the swap. The squared sum is at most $4(n norm(u)^2-(sum u_i)^2)=4n$. Thus $var(F)/n<=2/(n-1)$. This proves both lower comparisons with $L$. The direct label itself is admissible, completing Theorem 1. $□$


#next("4.1    What the sign can buy")
The oriented construction has an exact interpretation. Let $D$ here denote the best gain for labels $sigma(X) Y/sqrt(n)$ with any sign function and the original $M$ messages. Write $Z=X/sqrt(n)$. Then
$ D=max_(a_1,...,a_M) E max_(j<=M) (2 abs(ip(a_j,Z))-norm(a_j)^2). $
The vectors can be restricted to the closed unit ball in $V$. To prove this, first fix the encoder and orientation. The objective before optimizing the vectors is
$ E[2 sigma(X) ip(a_C,Z)-norm(a_C)^2]. $
Completing the square separately in each cell gives the maximizing vector $E[sigma(X)Z ∣ C]$ and precisely the gain of that label. In the opposite order of optimization the sign and index can be selected pointwise, giving the formula.

Hence $D$ equals the direct optimum with a codebook restricted to $M$ antipodal pairs, counting a pair at zero only once. Each line has a fitted common radius. In $L$, by contrast, a projection may use a different radius at every input. This proves
$ Q<=D<=min(S, Q_(n)(b+1), L), quad L-D<=2/(n-1) $
by Section 4. For every fitted pair the learner with an extra bit can match the loss sample by sample. It selects the signed codeword and uses the original output. A linear map acting on that word commutes with the sign, so the squared residual is the same. For four rows and no hint, $D=1/3$ whereas $S=1/2$. Higher features can matter.

== A second check on the direct limit
For a direct message with $k$ bits and gain $q$, the entropy bounds in bits read
$ log_2 N-k <= H(X ∣ C) <= sum_i H(X_i ∣ C) <= n h_(2)((1-sqrt(q))/2). $
For the last step apply Jensen across cells and positions. The function $v |-> h_(2)((1-sqrt(v))/2)$ is concave by the power series for $I$ or [6]. Taking $k=b+1$ in Theorem 1 therefore suffices for the positive-rate converse. For achievability, independent fair sign words give the usual Hamming covering estimate [5]. At any fixed distortion fraction above the inverse-entropy threshold and below one half, the chance all words miss a fixed input tends to zero. Projecting onto the selected word gives the squared correlation. Section 5 sharpens this reasoning to an error uniform over budgets.

#next("5    A common finite-length approximation")
Here and below logarithms without a base are natural. Put
$ I(a) = ((1+a) ln(1+a)+(1-a) ln(1-a))/2, quad 0<=a<=1, $
using $0 ln 0=0$. Let $a$ solve the increasing equation
$ n I(a) + ln(1+sqrt(n) a) = b ln 2, $
taking $a=1$ if the right side exceeds the endpoint.
#thm("Theorem 4.")[
  Uniformly in even $n>=4$ and integer $b>=0$,
  $ a^2-O(1/n) <= Q <= S <= a^2+O(1/n). $
  In particular $0<=S-Q<=O(1/n)$ at the same budget. All constants are absolute. The statement gives an order bound on the gap, not its sharp constant.
]
For example, at a budget of ten bits the approximation to $n Q$ is 10.75 for $n=100$ and 10.94 for $n=10000$. These are threshold values, with bounded but unspecified error in the scaled units.

The threshold locates the largest of many projections. For direct coding, independent random signs already suffice. For the converse one has to handle arbitrary real directions, and naively conditioning on balance would cost a spurious factor of order $sqrt(n)$. The logarithmic term is essential to the stated accuracy.

== Lower bound
Let $Z$ be the mean of $n$ independent fair signs. For $0<=t<=1$,
$ ℙ(Z>=t-2/n) >= c exp(-n I(t))/(1+sqrt(n)t) $
with an absolute $c>0$. Round $t$ down to the nearest nonnegative lattice point. By the two-sided Stirling bounds the atom there is at least $c_0 exp(-n I(t))/sqrt(n)$, also at the endpoints. This suffices for $t>=1/2$. For $t<1/2$ include the next $floor(c_1 sqrt(n)/(1+sqrt(n)t))$ atoms, for a small absolute $c_1$. Their arguments are at most $3/4$ and $n I$ increases by a bounded amount since $I'(u)=atanh u<=3u$ there. Summing proves the bound.

For any fixed source word, its normalized inner products with $M$ independent uniform sign words have exactly this independent law. Let $W$ be their maximum. Since $I(a)-I(t)>=a(a-t)/2$ for $t<=a$, independence gives
$ ℙ(W<t-2/n) <= exp(-c exp(n a(a-t)/2)). $
No independence between source coordinates was used.

#next("5.1    A cap on the balanced slice")
For $a>0$, substitute $v=n a(a-t)/2$ in the integral to obtain
$ E[(a-2/n-W)_+] <= 2/(n a) integral_0^infinity exp(-c exp(v)) dif v + E[(-W)_+]. $
Here the integral bounds the part with thresholds from $-2/n$ to $a-2/n$. For smaller thresholds use $E[(-W)_+]<=E abs(Z) 2^(-(M-1))<=2^(-(M-1))/sqrt(n)$ by singling out the first word and requiring all other projections to be negative. This is $O(1/(n a))$ since $M>=exp(n a^2/2)$, also under endpoint clipping. Thus $E W>=a-O(1/(n a))$. Some fixed book does at least this well in expectation over $X$. Send the winning index. Its sign word has norm $sqrt(n)$, so conditional expectation and Cauchy-Schwarz give $Q>=max(0,a-O(1/(n a)))^2>=a^2-O(1/n)$. The zero case is automatic.

#thm("Lemma 5.")[
  Suppose $0<a<1$, $a sqrt(n)>=1$, $h=atanh a$, $sum w_i=0$, $sum w_i^2=n$. There are absolute constants $C,B>0$ such that for every $u>=0$,
  $ ℙ(sum w_i X_i >= n a+u) <= C/(1+a sqrt(n)) exp(-n I(a)+B h-h u). $
]
*Proof.* Start from independent fair signs $xi_i$. Set $D=sum xi_i$, $Z=sum w_i xi_i$, and tilt by $exp(h Z)$, so the signs stay independent with means $tanh(h w_i)$. Write $ℙ_h$ for the tilted law. Conditioning the original law on $D=0$ gives the desired source. The denominator $ℙ(D=0)>=c/sqrt(n)$ by Stirling. Define the nonnegative tangent deficit
$ Delta = sum_i (ln cosh h + (h a)/2 (w_i^2-1) - ln cosh(h w_i)). $
Each summand is nonnegative by concavity of $v |-> ln cosh(h sqrt(v))$ on $v>=0$, since $tanh(t)/t$ decreases. As $I(a)=h a-ln cosh h$, the probability in the lemma is at most
$ C sqrt(n) exp(-n I(a)-Delta-h u)
   E_(h) [bold(1)_{D=0,Z>=z} exp(-h(Z-z))], quad z=n a+u. $

Put $s=min(h,1)$, $J={i: abs(w_i)<=10/s}$. On its complement, $a>=s/2$ and $ln cosh(h w_i)<=h abs(w_i)$ show each deficit is at least $h a w_i^2/4$ (use the tangent inequality at zero). If $sum_(i in J) w_i^2 < n/2$, this gives $Delta>=n a^2/8$.

#next("5.2    Keeping the probability of balance")
For any weights, $ℙ_(h)(D=0)<= C exp(2h)/sqrt(n)$. Indeed, at least $3n/4$ weights have magnitude at most two. For a tilted sign the squared modulus of its characteristic function at $theta$ is
$ 1-sech^2(h w_i) sin^2 theta. $
Integrating the product of the moduli over $[-pi/2,pi/2]$ with factor $1/pi$ bounds the mass at zero, since $D$ is even. The Gaussian integral bound gives the claim. Together with $exp(-n a^2/8)<=C/(1+a sqrt(n))$ this handles the large-deficit case.

Otherwise $sum_(i in J) w_i^2>=n/2$, $card(J)>=.99 n$, and $abs(sum_(i in J) w_i)<=n/10$ by centering and Cauchy-Schwarz on the complement. Expanding the square gives
$ sum_(i in J) (theta + t w_i)^2 >= n (.99 theta^2 - .2 abs(theta t) + .5 t^2) >= c n (theta^2+t^2). $
We claim for $tau=s/100$ and every interval $U$ of length $1/tau$,
$ ℙ_(h)(D=0,Z in U) <= C exp(20 max(1,h))/(n tau). $
To check this, majorize the interval indicator by a constant times the nonnegative function
$ 1/tau integral_(-tau)^tau (1-abs(t)/tau) exp("i" t(Z-z_0)) dif t
  = (sin(v)/v)^2, quad v=tau(Z-z_0)/2, $
where $z_0$ is its midpoint and the value at zero is one. Multiply by the Fourier integral for $D=0$ above before taking expectation. For $i in J$, $abs(theta+t w_i)<=pi/2+.1$, where $sin^2 x >= c x^2$. Also $sech^2(h w_i)>=exp(-20 max(1,h))$. The modulus of the joint characteristic function is bounded on the integration rectangle by
$ exp(-c n exp(-20 max(1,h))(theta^2+t^2)). $
Integrating in two dimensions proves the claim. Split $[z,infinity)$ into successive such intervals. In the tilted expectation they receive weights at most $exp(-j h/tau)$ for $j=0,1,...$. Their sum is bounded. Using $s>=a$ and $a sqrt(n)>=1$ proves Lemma 5. $□$

#next("6    Consequences across budgets")
*Completion of Theorem 4.* Use Lemma 5 with $w=sqrt(n)u_j$, for both signs of every direction. Put $V=F/sqrt(n)$. The threshold equation and a union bound imply
$ ℙ(n(V-a)>=u) <= min(1,C exp(B h-h u)). $
Thus $E[(V-a)_+^j] <= C_j n^(-j) (1+1/h)^j$ for $j=1,2$ by integrating from $B$ onward and bounding the first interval trivially. Because $h>=a$ and $n a^2>=1$, expanding the square gives $E V^2 <= a^2+O(1/n)$. If $a sqrt(n)<1$, the budget is bounded since $I(a)<=a^2$ (use the nonnegative Taylor coefficients and $I(1)=ln 2$). Then $L<=M/(n-1)$ by summing the individual second moments. For $a=1$ use the norm bound. Apply Theorem 1. $□$

#thm("Corollary 6.")[
  $S=Theta(min{1,(b+1)/n})$. For $b/n -> R_0 in (0,1)$, both optima tend to $(1-2 h_2^(-1)(1-R_0))^2$, with binary entropy inverted on $[0,1/2]$. If $b -> infinity$, $S/Q -> 1$ uniformly along such sequences. For $1<=b=o(n)$, either optimum $q$ satisfies
  $ n q = 2b ln 2 - ln(1+b) + O(1+b^2/n). $
]
*Proof.* Revealing $r<n$ values gives $r/(n-1)$ as shown in Section 7. Orienting $b+1$ values gives $(b+1)/(n-1)$ until saturation. For the upper bound use $I(a)>=a^2/2$. For the limit use $I(a)=(ln 2)(1-h_(2)((1-a)/2))$. The direct lower bound with $r=min(b,n-1)$ gives the relative claim. In the last regime $n a^2=Theta(b)$ by the threshold equation and $I(a)=a^2/2+O(a^4)$, which yields the expansion. $□$

At a rate bounded away from zero and one, putting $a_0=I^(-1)(b ln 2/n)$ gives the more explicit correction
$ q=a_0^2 - a_0/(atanh(a_0)) (ln n)/n + O(1/n). $
This follows by Taylor expansion on a compact subinterval. This precision at positive rates alone would not justify taking the rate to zero.


#v(7pt)
#align(center,image("curve.pdf",width:95%))
#text(fill:dim,size:10pt)[Figure 1. The encoder can gain by reading the full column. The dashed line limits raw probes to the bit budget or one more.]
#next("7    How many rows must be read?")
The encoder can choose input coordinates one at a time using answers so far. Count only distinct coordinates inspected by this encoder. Label construction still has the full record. There is no shared randomness with the rule.
#thm("Theorem 7.")[
  For even $n>=6$ and $1<=r<=n-1$, any encoder reading at most $r$ rows and any admissible label have gain at most $r/(n-1)$, regardless of message length. The bound is attained by $r$ direct values or $r-1$ relative bits. For $n>=8$ the minimum number of messages attaining this read limit is
  $ 1/2 sum_(j=max(0,r-m))^min(r,m) binom(r,j). $
]
*Attainment.* Read $r$ fixed coordinates. If their sum is $s$, each unread coordinate has conditional mean $-s/(n-r)$. Pairwise correlation $-1/(n-1)$ gives $E s^2=r(n-r)/(n-1)$, so the expected normalized squared centroid is $r/(n-1)$. For relative coding send the observed values multiplied by the first, omitting that constant entry. Label by $X_1 Y/sqrt(n)$ when row one is the anchor. The two opposite transcripts have the same oriented centroid, giving the same gain. There are as many distinct relative messages as stated, since a transcript with $j$ positives is feasible exactly when $0<=m-j<=n-r$.

*Converse.* Pad paths to exactly $r$ distinct probes. Sending the entire transcript can only increase the gain for a fixed target. Indeed, after subtracting the row means as in Proposition 2, we simply project onto a larger space. In each leaf the observed signs and indices are fixed, and the rest is a uniform slice. The sequence of answers has the law of sampling without replacement even under adaptive probes. It suffices to bound each leaf by its direct value
$ z=norm(E[X ∣ A])^2/n=(r+s^2/l)/n, quad l=n-r. $
For $l=1$ or a deterministic remainder $z=1$. Otherwise the normalized second moment has eigenvalues $z$ on the mean line and $(1-z)/(l-1)$ on the unread zero-sum space, and zero elsewhere. Indeed exchangeability makes the covariance scalar on this latter space and it has trace $1-z$. The mean is orthogonal to it.

#next("7.1    The leaf bound and its equality case")
For $r=1$ we have $z=1/(n-1)=1/l$. For $r>=2$ we have $r l>n$ when $l>=2$ and $n>=6$, so the first eigenvalue is maximal and simple. For $r>=3$ the average of $rho^2$ against any fixed leaf member is
$ z^2 + (1-z)^2/(l-1), $
since the squared projection of that normalized member on the mean line is $z$. Applying Lemma 3 to the row sum gives at most $z$ if
$ (n-3)l z >= n+l-4. $
For $n>=8$, even $z=r/n$ gives strict inequality. The difference after multiplication by $n$ is concave in $r$ on $[3,n-2]$, with endpoint values $n^2-11n+27$ and $(n-2)(n-6)$. At $n=6,r=3$ use $z>=5/9$, and at $r=4$ use $z>=2/3$. In fact the slack between $z$ and the affine bound is
$ frac((1-z)((n-3)l z-(n+l-4)),(n-2)(l-1)). $

*Small read counts.* On the full slice $K_k/N$ is a projection divided by $d_k$. For a leaf of probability $p$, disjoint from its negative, the norm of $frac(K_(k)[A],abs(A))$ is at most $1/(2p d_k)$. Extend a test vector by parity $(-1)^k$ to the opposite leaf and by zero elsewhere. Its squared norm doubles and its quadratic form quadruples. For $k>=2$, $d_k>=n-1$ at $n=6$ and $d_k>=2(n-1)$ at $n>=8$. Indeed $d_k=binom(n,k)(n-2k+1)/(n-k+1)$ has successive ratios $(n-k+1)(n-2k-1)/((k+1)(n-2k+1))$ decreasing up to the middle. Check the two endpoints $d_2=n(n-3)/2$ and $d_m=binom(2m,m)/(m+1)$, the latter growing by $(4m+2)/(m+2)$ per increment of $m$.

At $r=1$, $p=1/2$ suffices. At $r=2$, opposite signs give $p=n/(4(n-1))$ and $z=2/n$. Equal signs give $p=(n-2)/(4(n-1))$ and $z=2/(n-2)$. Both satisfy $1/(2p d_k)<=z$, strictly for $n>=8$. This proves the claimed read bound on all leaves.

The dimension estimate uses an actual restriction of a projection. No lower bound on the probability of an arbitrary message is available or needed. At $n=4$, the second level has dimension two, below the first dimension three. Even zero bits then beat the one-read direct value, as Table 1 shows.

#next("7.2    When messages can be merged")
For $n>=8$, $r>=2$ and $z<1$, only the simple first-level mean direction can attain the leaf bound. Equality forces full energy there and identical coefficient vectors throughout the leaf, since the constant vector is the unique maximizing line of the first Gram matrix. The latter follows by taking inner products of each normalized member with the mean. Thus the centered rule prediction on that leaf is a nonzero linear map of the permuted centroid.

Suppose two leaves share a message at the optimum. Equality in conditional Jensen forces the two rule predictions to agree at every permutation, hence their mean squared norms $z$ agree. For two nondeterministic leaves with centroids $u,v$, choose a common nonzero scalar component. There are centered vectors $a,b$ with
$ ip(a,pi u)=ip(b,pi v) quad "for all" pi. $
The cross moment of these sides is $ip(a,b) ip(u,v)/(n-1)$ by sampling without replacement. Equality in Cauchy-Schwarz requires collinear centroids. Their known entries have absolute value one and the others strictly less. Hence their lists of known indices coincide, with all observed signs equal or all opposite. A deterministic tree has at most two such leaves. For deterministic leaves the distinct full columns must be opposite to share a message, by the argument in Section 8. A deterministic and a nondeterministic leaf have unequal $z$. Counting answer sequences proves the claim. For $r=1$ the formula gives one. $□$

== Why read more than the message length?
For $b -> infinity$ and $b=o(n)$, unlimited reads can improve the optimal leading gain over $b+1$ probes by the factor $2 ln 2$. There is also a fixed example. Read 15 entries, apply a fixed sign mask and round to the nearest binary Hamming $[15,11,3]$ codeword. A parity-check matrix with all fifteen distinct nonzero four-bit columns assigns every nonzero syndrome to a single error. The all-ones word belongs to the code. Opposite codewords can therefore share one of $2^10$ messages by orienting the label.

A uniform mask makes the 15 masked signs uniform, so the expected number of corrected bits is $15/16$. Fix a mask doing at least as well on average. Undo the mask on the oriented representative and pad with zeros. Projecting on this vector as in Section 4 gives gain at least $(15-30/16)^2/(15 n)=735/(64 n)$, exceeding $11/(n-1)$ for even $n>=24$. This construction counts encoder reads only.

#next("8    Endpoints and exact small budgets")
*Perfect gain.* For every even $n$, $S=1$ precisely when $M>=N/2$, whereas $Q=1$ precisely when $M>=N$. The direct claim follows from zero conditional variance. For the relation label, encode antipodal classes and orient by the first sign. Conversely, the maximum is attained by Proposition 2. Equality forces unit norm, zero message mean and exact prediction from the rule and message. If $x,x'$ share a cell, its common prediction as a function of permutation is invariant under transposing indices of equal color in either word. Unless the words coincide up to sign, their two within-color clique partitions together give a connected graph. Indeed the second partition must join the two first classes. Edge transpositions then generate every permutation, forcing a constant prediction, impossible. This also proves the deterministic claim used above. For $n=2$ no relation hint is needed.

*Zero and one bit.* For $n>=6$, compression of the full projection to any cell of probability $p$ gives norm at most $1/(p d_k)$. Since all nonconstant $d_k>=n-1$, summing gives $S<=M/(n-1)$. For direct labels the conditional second moment of the normalized centroids has rank at most $M-1$ (their average is zero) and is dominated by the unconditioned second moment, with norm $1/(n-1)$. The read constructions thus give
$ S_(n)(0)=1/(n-1), quad Q_(n)(0)=0, quad S_(n)(1)=2/(n-1), quad Q_(n)(1)=1/(n-1). $

#align(center)[
  #set text(size: 11pt)
  #table(columns: (auto,auto,auto,auto,auto,auto,auto),inset: (x:9pt,y:5pt),stroke: none,
   fill: (x,y)=>if y==0 {ink} else if calc.odd(y) {rgb("#edf5f4")},
   ..("Rows","Target","0 bits","1 bit","2 bits","3 bits","4 bits").map(x=>text(fill:white,x)),
   [4],[$Q$],[0],[$1/3$],[$2/3$],[1],[1],
   [4],[$S$],[$1/2$],[$5/6$],[1],[1],[1],
   [6],[$Q$],[0],[$1/5$],[$2/5$],[$3/5$],[$13/15$],
   [6],[$S$],[$1/5$],[$2/5$],[$3/5$],[$13/15$],[1])
]
#text(size:10pt,fill:dim)[Table 1. Exact optima for the two smallest nontrivial slices. Six rows require five bits for perfect direct output. The first row in each pair optimizes the encoder as well.]

#next("8.1    Verifying the table")
*Four rows.* The normalized input vectors form three perpendicular antipodal pairs. Each direct cell contributes at most $1/6$ because only unpaired axes contribute, and its sum has squared norm at most its size. For two or four cells partition without antipodal collisions. The no-bit case has zero direct gain.

For relation labels we can group by antipodal class. Level one is orthogonal on the three representatives. Level two has diagonal one and off-diagonal $-1/2$. On all three the latter has top eigenvalue $3/2$, giving at most $1/2$ after normalization. Represent class $i$ by $v_i=(3e_i-bold(1))/sqrt(6)$. The label $v_(i(x)) ⊗ v_(i(y))$ attains this value since the rule permutes classes and the average squared Gram entry is $1/2$. With two cells use a singleton class and a pair. The pair has normalized norm $3/4$ on level two, attained by giving opposite signs to the two output simplex labels. This gives $(1+2 ⋅ 3/4)/3=5/6$. Thus even an additional direct bit need not suffice.

*Six rows.* On distinct classes all nonconstant kernels have absolute value at most $1/3$ by the formula of Section 2. For $s$ representatives the row bound is $1/3+2/(3s)$ after normalization. Since there are ten classes it gives $S<=1/3+M/15$. The two-bit bound is attained by three observed values oriented by the first. For eight messages, take representatives with first sign positive. Index these by the two other positive positions, viewed as edges of the complete graph on five vertices. Pair two incident edges twice using four distinct edges, leaving six singletons. The two inner products within pairs are $1/3$. Orienting by the first sign attains $13/15$.

For direct cells the same row estimate on twenty words gives $Q<=1/3+M/30$ because opposite words have inner product $-1$ and the direct quadratic form uses constant coefficients. Three raw values attain the bound for eight messages. Split four disjoint adjacent pairs from the twenty words, leaving twelve singletons, to attain it for sixteen. For four messages one more finite check suffices. For subsets of size one through ten the maxima of $norm(sum_(x in A) x)^2$ are
$ 6,16,30,48,54,72,78,88,102,120. $
The remaining sizes follow by complements. To reproduce this exhaustive certificate, form all subset sums of each half of the twenty words, retaining sizes, and add all $1024^2$ pairs as in #raw("checks.py"). Each squared sum is at most $12 |A|$, giving $Q<=4 ⋅ 12/(20 ⋅ 6)=2/5$. Two raw values attain it.


#next("9    Where the comparison stops")
*Information constraints.* With only a global mean square norm constraint of one, spend a bit on the event $X=x_0$ and use $sqrt(N) Y/sqrt(n)$ there, zero elsewhere. The gain is one. If the encoder sees the permutation, send its parity sign times $Y_1$. That single bit is independent of $Y_1$ but together with the rule determines it. A rule-aware label can use parity directly without a message.

Pooling logs changes the answer too. For $k$ independent columns with one rule, give each row its $k$-sign signature. When all signatures are distinct, recover the rule from the two tables and use its parity sign as the scalar label, otherwise use zero. Success depends only on the inputs. Thus the no-message gain is the square of the success probability. Each pair collides with probability $((m-1)/(2m-1))^k$. A union bound gives gain approaching one already for $k>=(2+epsilon) log_2 n$ with fixed $epsilon>0$. This is an illustrative sufficient condition.

== Equal input reads and the learning signal
For any row-stochastic matrix $P$ produced without the payload, replacing a partially observed vector (completed by conditional means) and target $y$ by their common sign flips leaves $norm(P x-y)^2$ identical, including all parameter gradients. This holds also for copying and overwriting. Relative bits save communication only within this implementation.

Here is a different, testable distinction. For one row let $p$ be the predicted distribution and $e$ the true source indicator. Put $H=I-frac(bold(1)bold(1)^top,n)$, $B=frac((n-1)X X^top,n)$. With $y=e^top X$, the rescaled full squared loss has row gradient $B(p-e)$, whereas a relation regression to $(n-1)y X/n$ from $p-bold(1)/n$ has gradient $H p-B e$ on the simplex. Interpolate by
$ g_beta=(1-beta)H p+B(beta p-e). $
With $p,e$ fixed independently of the balanced payload, $E B=H$ and $B^2=(n-1)B$. Therefore
$ E g_beta=p-e, quad E norm(g_beta-(p-e))^2=(n-2) norm(H(beta p-e))^2. $
The trace of the noise covariance vanishes for the full loss at the correct source but persists for relation regression. At a wrong vertex the ordering reverses. This is a comparison in probability coordinates before applying the softmax Jacobian. Optimizer dynamics, clipping and cross-entropy are separate issues.


#next("10    Learning an executor from logs")
We separately test which supervision helps a learner. Each example has ten rows. A primitive sorts by fresh keys in ascending (A) or descending (D) order, swaps two named positions (S), or copies one named position onto another (C). Coordinates and operands refer to the current table. The interpreter gives an output-to-source map. It can execute the task perfectly if available at deployment.

Training draws a uniform pair from AA, AD, AC, DA, DD, SC and CS. With probability 0.4 we instead use a single uniform primitive. Development pairs are DS, CD and SA. Test pairs are AS, SD, DC, CA, SS and CC. The sets are disjoint. Each panel cycles through its pairs uniformly, with fresh operands and keys. We use 300 development and 600 test programs (instances, allowing repeated operands). Each program is evaluated on eight independent columns, six with five positives and two with two and eight positives respectively. The original payload is available at deployment. No labels or auxiliary targets enter deployment.

== Network and comparison
The same module is applied to both steps. It sees one-hot positions and operation, keys for a sort, and two operand flags for updates. A linear embedding, one pre-norm Transformer block (width 32, two heads, feedforward width 64, no dropout), layer normalization and a linear map give source scores for each destination. Row softmax gives a stochastic matrix. Compose by matrix multiplication in execution order. The inductive bias supplies composition, not a sorting or update algorithm. This limits what one can infer about learning programs from scratch.

The joint-input control uses the same architecture and reads the payload in the extra scalar channel at the first step and its soft update at the second. All other arms use zero in that channel. They can reuse one map for all eight columns. Joint input requires recomputation. At test we take the sign of the matrix times the complete new column, counting zeros as errors. We also compare each row's largest weight to its true source, requiring every destination correct on every column for strict route recovery.

A single CPU thread trains on fresh balanced columns at batch size 32. Initialization and sample streams are paired by seed, job order shuffled. Each arm gets two AdamW learning rates (0.0015 and 0.004), two development seeds each, gradient norm clipping at one and 1,200 updates. Choose by mean eight-column success at the final step on development, breaking ties to the lower rate. Then run six new seeds with one fixed test panel.

#next("10.1    Measurements on held-out programs")
#let tab(rows) = {
  set text(size:10.4pt)
  align(center, table(columns:(auto,auto,auto,auto,auto,auto,auto),stroke:none,inset:(x:5.5pt,y:4pt),
    fill:(x,y)=>if y==0 {ink} else if calc.odd(y) {rgb("#eff6f5")},
    ..("Training","Rate","Route","Column","All 8","8 s","Train s").map(x=>text(fill:white,x)),
    ..rows.map(r=>r.split("|")).flatten()))
}
#tab((
"One value|L|17.14|23.48|16.14|12.97|61.0",
"One relative bit|L|24.56|31.30|23.14|17.08|61.7",
"Two values|L|24.56|31.30|23.14|19.17|61.1",
"Three values|H|20.50|28.71|20.03|20.22|61.0",
"Three relative bits|L|29.86|40.06|27.61|25.81|61.5",
"Four values|L|29.86|40.06|27.61|26.78|61.5",
"Eight centroids|L|23.17|32.83|21.56|17.56|62.7",
"Eight lines|H|27.14|35.31|26.03|22.92|61.5",
"No hint, products|H|39.28|52.12|33.94|33.06|59.9",
"Full squared|H|38.03|51.05|34.19|33.00|60.5",
"Full cross-entropy|H|42.92|55.54|38.75|35.61|61.5",
"Joint input|H|23.83|51.29|32.50|32.31|62.0",
"True routing|H|43.00|56.04|39.89|38.44|60.6"))
#text(size:10pt,fill:dim)[Table 2. Percentages averaged over six seeds. L and H denote the lower and higher rates. Route, a whole balanced column and all eight columns use 1,200 steps. The next column measures all eight at the last 25-step checkpoint within eight training seconds. The last column totals training seconds across the six final runs.]

*Costs.* Raw observations rotate with the step and complete unseen entries by their conditional mean. Relative observations read one more row. For both three-bit books we read all ten rows and run an eight-way search. We fit eight centroids or eight signed pairs on the full balanced input slice by 12 restarts of up to 30 Lloyd steps. The line encoder sends only the index and flips the output label as needed. These are heuristics. One raw value is provably optimal for one direct bit in the ideal permutation model.

All these arms regress by squared error. No-hint regression builds the ten-by-ten product target in Section 9 from the complete log. Full and joint cross-entropy use the assigned probability $(1+y_(i)(P x)_i)/2$, floored at $10^(-7)$. Direct route supervision uses privileged indices. The budget includes setup, fitting, data generation, targets and updates. It excludes evaluation, snapshot copies and logging. Total measured run wall times including those items were 537.25 seconds for tuning and 804.35 for the main test runs. Process startup, panel creation and warm-up are outside these sums.


#next("10.2    What reversed, and what did not")
At fixed steps, true routing scored 39.89% across all eight columns. Full cross-entropy scored 38.75% and won three of six paired comparisons with true routing. Without privileged supervision it was the strongest mean. The no-hint product target reached 33.94%, beating full cross-entropy once. Dropping any one seed leaves a deficit of 2.87 to 6.73 percentage points. At eight seconds, products won four pairings but lost on average by 2.56 points. Seed 713 alone gives 96 versus 207 successful programs out of 600 at that cut. Removing it changes the sign of the mean difference.

#thm("A sensitivity check.")[
  Three-bit lines beat three-bit centroids in five seeds with the development-selected rates (26.03% versus 21.56% on all eight columns). Development had no eight-column successes for the centroid arm at either rate. In a post hoc check with both learning rates fixed at 0.004, centroids scored 28.44% and won five seeds. At eight seconds they scored 26.25% against 22.92% for lines.
]
On the exact ten-row source with an ideal uniform permutation head, the fitted lines have gain 0.42274 and the centroids 0.31637 by enumeration. Their ordering did not carry over to the common-rate network test.

We ran 24 additional jobs (243.53 seconds of run wall time) to obtain a common higher rate for all distinct losses. One, two and four values reached 9.81%, 18.06% and 27.75%. The relative losses duplicate two and four values exactly at matched settings. The corresponding fixed-step metrics agreed on every paired run in both original stages. Timing cutoffs can select different update counts.

*What generalizes?* With copy operations, full cross-entropy scored 39.33% versus 36.06% for products. On the three permutation-only test pairs they scored 38.17% versus 31.83%. The two skewed columns both passed for 51.00% versus 47.58%. These are different tests with different chances of accidental agreement. For example, in seed 713 on program 1 (zero-based, SD), full cross-entropy sent destination 2 to source 9 instead of 7. Columns 5 and 7 (one-based) still passed.

The joint network's entire argmax map stayed unchanged over the eight inputs in only 38.19% of programs. Its strict success on one payload was 28.00% and fell to 23.83% on all eight. Reusable maps get consistency by construction. Neither consistency nor pleasing averages imply successful execution on new tasks. All arms share the same six seeds and the same test panel. They provide descriptive comparisons, with limited tuning and shared-host timing variation.


#next("11    Relation to prior work and limitations")
*Spectra and correlation.* Brouwer et al. [1] supply the polynomial formula and recurrence. Corollary 3.11 identifies an extremal eigenvalue beyond the middle distance. Our use requires a quadratic bound at all distances, including zero correlation, and a way to sum over cells without optimizing on rare events. The swap spectrum is from Filmus and Mossel [2]. Conditional maximal correlation in Yu [3, Theorems 3 and 4] takes an essential supremum over cells. For the rule and the log conditioned on the message, a bit marking a singleton already makes that quantity one. On this cell the nonconstant $Y_1$ is determined by the rule as well as by the log. Drach et al. [4, Theorems 1, 2 and 7] relate projection to quantization and bound correlation for cardinality-restricted functions. Here cardinality constrains a message on one part of a log. The vector label can use the whole pair.

*Coding.* Classical binary distortion and random coding [5,6] explain the curve. The direct problem also connects to the average diameter of subsets [7,8] and score quantization [9]. For example, taking $X$ as the sufficient statistic for an exponential family on the slice makes $n Q$ the maximum trace of the quantized Fisher information at parameter zero. These links motivate the baseline. The claims of interest are the bounded-label reduction, read limit and uniform comparison including the transition from few bits. We do not claim priority for standard ingredients or uniqueness of these arguments.

*Learning.* Multi-token prediction [10], future summaries [11], token order prediction [12] and predictive representation learning [14,15] already vary the supervision or its access to the future. Neural execution of binary permutations has also been studied with structured samples and neural tangent kernels [13]. Our experiment is a small test of the distinction between message size and data access. The rule distribution is nonuniform and includes noninvertible maps. The theorem does not rank the training losses. The trial provides no evidence of a general improvement over complete-input training, no language-model evaluation and no claim of model acceleration.

*Limits and proof status.* We have not found a sharp constant for the uniform additive gap or a closed form for every fixed bit budget. The finite optimization can be very large. The companion Lean files check the spectral induction, conditional matrix bound, sign and moment arguments under explicit hypotheses. They do not formally derive the Johnson basis, Fourier cap estimate or the full optimization. A separate rational check in #raw("swap_check.py") reconstructs the projectors from actual transpositions for even lengths four to twelve. See the formal inventory. The research question and experiments were developed with substantial AI assistance, including derivation, code, formalization and drafting. Independent peer review has not been performed.

#next("References")
#set text(size:11.1pt)
#let ref(i,authors,title,url,note) = block(above:7pt,below:7pt)[
  #set par(hanging-indent:1.7em,leading:.6em,justify:false)
  #text(fill:dim)[#i.] #authors #link(url)[#title]. #note]
#ref(1,"A. E. Brouwer, S. M. Cioabă, F. Ihringer and M. McGinnis.",
"The smallest eigenvalues of Hamming graphs, Johnson graphs and other distance-regular graphs with classical parameters","https://arxiv.org/abs/1709.09011","§3, especially Proposition 3.2 and Corollary 3.11.")
#ref(2,"Y. Filmus and E. Mossel.","Harmonicity and invariance on slices of the Boolean cube","https://arxiv.org/abs/1507.02713","§3 and Lemma 3.13.")
#ref(3,"L. Yu.","On Conditional Correlations","https://arxiv.org/abs/1811.03918","Theorems 3 and 4.")
#ref(4,"D. Drach, T. Berg, O. Ordentlich and O. Shayevitz.","Maximal correlation under cardinality constraints","https://arxiv.org/abs/2608.16397v1","Theorems 1, 2 and 7.")
#ref(5,"V. Kostina and S. Verdú.","Fixed-length lossy compression in the finite blocklength regime","https://arxiv.org/abs/1102.3944","Theorems 15 and 16.")
#ref(6,"O. Ordentlich and O. Shayevitz.","Minimum MS. E. Gerber’s Lemma","https://arxiv.org/abs/1506.00253","Binary entropy and conditional variance.")
#ref(7,"R. Ahlswede and I. Althöfer.","The asymptotic behaviour of diameters in the average","https://www.math.uni-bielefeld.de/ahlswede/homepage/public/88.pdf","Theorem 1.1.")
#ref(8,"L. Yu and V. Y. F. Tan.","An improved linear programming bound on the average distance of a binary code","https://arxiv.org/abs/1910.09416","")
#ref(9,"L. P. Barnes, Y. Han and A. Özgür.","Lower bounds for learning distributions under communication constraints via Fisher information","https://arxiv.org/abs/1902.02890","Theorem 2.")
#ref(10,"DeepSeek-AI.","DeepSeek-V3 Technical Report","https://arxiv.org/abs/2412.19437","§2.2.")
#ref(11,"D. Mahajan et al.","Beyond Multi-Token Prediction: Pretraining LLMs with Future Summaries","https://arxiv.org/abs/2510.14751v2","Equations 11–13.")
#ref(12,"Z. M. K. Zuhri, E. H. Fuadi and A. F. Aji.","Predicting the Order of Upcoming Tokens Improves Language Modeling","https://proceedings.mlr.press/v306/zuhri26a.html","ICML 2026.")
#ref(13,"A. Back de Luca, G. Giapitzakis and K. Fountoulakis.","Learning to Add, Multiply, and Execute Algorithmic Instructions Exactly with Neural Networks","https://arxiv.org/abs/2502.16763v4","")
#ref(14,"M. Levy, A. Lidayan and Y. Goldberg.","Predictive Closure: A Set-Level Characterization of JEPA’s Feature Selection","https://arxiv.org/abs/2610.27364","")
#ref(15,"Y. Liu, Z. Huang and J. Q. Shi.","I Act Therefore I Am: When Is JEPA’s Action-Conditioning Enough to Learn Causal Mechanisms?","https://arxiv.org/abs/2609.31161","")


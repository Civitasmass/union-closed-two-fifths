# A second posterior resampling bound for union-closed families

## Result and reproduction

For every finite union-closed family with nonempty union, some element has frequency at least
\[
 \boxed{\displaystyle C_* = \frac{3556098190011}{8890000000000}>0.4000110449.}
\]
Thus the infimum \(C_6\) in the question is at least \(C_*\). The ground set size is unrestricted. This is a computer-assisted proof. From the repository root, run

```sh
python3 -B verify.py
```

Use Python 3.9 or later with assertions enabled. The verifier reads the pinned pure-integer witness file `cert/c6_v4_rows.json.gz` (verified by SHA-256) and uses only the Python standard library. The proof uses natural logs. The checker uses integers and rational numbers for acceptance, including directed bounds for logs. Floating point helps find test points. Every successful test point must then pass an integer inequality. Section 10 separates the independent word diagnostics from the universal proof.

The main change is a second posterior draw with its **own entropy coefficient**. Its input is the actual pair of words that produced the first cross-union. This pays for information lost on conditioning the first cross-union on the four pasts. A useful way to apply the second draw is to transfer a choice of predictors from each first table separately to the second table. The two first histories in this transfer may be arbitrarily dependent. A smaller tail entropy coefficient then requires a change to vertex mixing.

I chose a small second-stage weight because (5) alone loses only \(\alpha/4\) of the first output in the low bands, while the stronger estimate (9) already reverses the sign of the old split with this weight. Section 11 quantifies both the gain and the remaining obstruction. The proof is a feasibility certificate for this choice of constants.

All inequalities needed for the theorem are derived from first principles below, and all witness data are checked directly by `verify.py`. No external preprints, search programs, or previously certified numerical bounds are used as premises.

## 1. The word inequality and its implication

For a law on binary words of length \(n\), let \(X,Y\) be independent words of this law. Union is bitwise OR. Define
\[
 s=0.599989,\qquad b=0.778,\qquad \alpha=0.036,\qquad \delta=0.0000002 .
\]
Every decimal used as a parameter is exact. We prove, for all laws with every omission probability at least \(s\),
\[
 (1-\alpha)H(U)+\alpha H(V)+bH(Z)\ \ge\ (1+b+\delta)H(X).                 \tag{1}
\]
Here are the draws defining the three outputs.

1. Take the receipt \(Z=X\cup Y\). Given the **whole** receipt, draw two independent ordered pairs \(A,A'\) from \((X,Y)\mid Z\). Put \(D=(A,A')\).
2. Select one arm from each pair and call the ordered pair of selected words \(P\). Put \(U=P_1\cup P_2\). Each of the four fixed selections has the same law of \(P\), by swapping arms within returns. Exchanging the returns makes \(P\) exchangeable.
3. Given the **whole** \(U\), draw two independent copies of \(P\mid U\), with joint word \(D_2\). Let \(V\) be the union of one arm from each of these copies. Again all four laws coincide.

In particular the input at step 3 need not have independent arms. If the original support is union-closed all three outputs lie in it.

First deduce the theorem assuming (1). Write \(p\) for the largest frequency of a uniform family of size \(M_0\ge2\). If
\[
 p<C_*=(1-s)(1+b+\delta)/(1+b),
\]
choose a real \(a\le1\) with \(a>(1+b)/(1+b+\delta)\) and \(ap\le1-s\). On \(N\) disjoint copies use a single coin to take the uniform product with probability \(a\), and the all-zero word otherwise. The support is contained in the product family with the empty set adjoined, still union-closed. The input entropy is at least \(aN\log M_0\) by conditioning on the coin. Each output entropy is at most \(\log(M_0^N+1)\). Apply (1), divide by \(N\log M_0\) and let \(N\to\infty\) to contradict the choice of \(a\). A singleton with nonempty union has frequency one. The general law hypothesis of (1) is only needed at cap \(1-s\), slightly below \(C_*\).

## 2. Exact accounting in one coordinate order

Entropy of a bit with omission probability \(x\) is \(h(x)=-x\log x-(1-x)\log(1-x)\), with zero terms omitted throughout. We use the entropy chain rule and nonnegativity of relative entropy \(D_{\rm KL}(p\Vert q)=\sum p\log(p/q)\). The former follows by factoring joint probabilities, the latter from \(\log t\le t-1\). Factoring probabilities by a statistic gives the divergence of its law plus the mean conditional divergence. This proves data processing, and in particular conditioning reduces entropy via conditional mutual information. These facts apply also by limits at zero probabilities.

For a generic exchangeable pair of words \(R\), write \(T\) for its receipt and \(J^*\) for the concatenated two posterior returns. Each marginal return is distributed as \(R\). The receipt is determined by either return. Consequently
\[
 H(J^*)=H(T)+2H(R\mid T)=2H(R)-H(T).
\]
At coordinate \(i\), write \(h_R=H(R_i\mid R_{<i})\), \(u_R=H(T_i\mid R_{<i})\), \(j_R=H(J^*_i\mid J^*_{<i})\), \(v_R=H(T_i\mid J^*_{<i})\). Write \(w_R\) for the average of the four cross-output bit entropies given \(J^*_{<i}\). Then
\[
 v_R\le u_R,\qquad j_R\le v_R+2(h_R-u_R).                              \tag{2}
\]
Indeed, reveal the current receipt bit first, and bound the remaining entropy by summing two entropies given just the respective own past and the receipt bit. The output past is a function of the joint past, so the whole cross-output entropy is at least \(\sum_i w_R\).

Use subscripts 1 and 2 for \(R=(X,Y)\) and \(R=P\), respectively. Suppress subscript 1 on \(u,j,v,w\), write \(F=D_{<i}\), and let
\[
 Q=\Pr(X_i=0\mid X_{<i}),\quad m=E Q,\quad e=E h(Q),\quad u=E h(Q\widetilde Q)
\]
where \(\widetilde Q\) is independent with the same law. Thus \(h_1=2e\) and \(m\ge s\). Set \(L_2=2h_2+w_2-j_2\). The exact identities and lower bounds are
\[
 H(Z)=4H(X)-\sum_i j,\quad H(U)\ge\sum_i w,\quad
 H(U)+H(V)\ge\sum_i L_2 .
\]
In fact \(H(U)-\sum_i w=\sum_i[(u_2-w)+(2h_2-u_2-j_2)]\). Both terms are nonnegative by conditioning and (2). The first uses the fact that a selected pair's past is a projection of \(F\). This decomposition is the reason to use a second posterior draw. It recovers an exact accounting of the first output's conditioning loss in the part given weight \(\alpha\).

Since \(1-2\alpha\ge0\), it suffices to prove at each site
\[
 S_i=(1-2\alpha)w+\alpha L_2-bj+(3b-1)e\ge\delta e.                  \tag{3}
\]
Indeed sum this inequality and apply the three displayed word bounds with weights \(b,1-2\alpha,\alpha\), respectively.

### The common table

Code the state of an ordered pair at a site by 0 for both arms omitted, 1 or 2 for just that arm omitted, and 3 for neither omitted. At either stage, conditional on the joint past, the current return states have a table \(J\) supported on \((0,0)\) and \(\{1,2,3\}^2\). This follows from equality of the receipt bits. It remains true after any refinement. Write \(z=J_{00}\), and \(Q_J\) for the normalized nine-cell tail when \(z<1\). Terms weighted by \(1-z=0\) are defined as zero. The four output omission probabilities are \(p_{ab}=z+J_{ab}\), \(a,b\in\{1,2\}\). Put
\[
 W(J)=\tfrac14\sum_{a,b=1,2}h(p_{ab})\ge \tfrac34 h(z).             \tag{4}
\]
At fixed \(z\) the left side is concave in the tail. At each vertex at most one of the four entropies changes from \(h(z)\) to zero. For \(0<z<1\), equality requires a tail concentrated at one of the four singleton-output cells, by strict concavity of \(h\). Averaging gives \(w_R\ge3v_R/4\). Thus
\[
 L_2\ge 2u_2-v_2/4\ge 7u_2/4\ge 7w/4.                              \tag{5}
\]

## 3. The low entropy end

Let \(c_L=1-\alpha/4=0.991\). Equations (2), (4), (5), and \(b\ge3c_L/4\) give
\[
 S_i\ge c_L w-bj+(3b-1)e
 \ge 2bu+(3c_L/4-b)v-(1+b)e
 \ge (b+3c_L/4)u-(1+b)e .
\]
This covers \(e=0\). For \(0<e\le10^{-10}\) take \(A(x)=h(x)/x\), decreasing from infinity to zero, and choose \(q\) with \(A(q)=e/m\). We need
\[
 u\ge m^2 A(q^2).
\]
Indeed under the size-biased law \(x\,d\Pr_Q(x)/m\), the expectation of \(A\) is \(e/m\). The expectation of \(A\) of the product of two independent size-biased draws is \(u/m^2\). For fixed \(0<y\le1\), \(A(yA^{-1}(t))\) is convex. Since \(A'(x)=\log(1-x)/x^2\), its derivative at \(t=A(x)\) is \(\log(1-xy)/(y\log(1-x))\). Differentiating gives \(\frac{d}{dx}\frac{\log(1-xy)}{y\log(1-x)} = \frac{y\phi(x)-\phi(xy)}{y(1-x)(1-xy)\log^2(1-x)}\le 0\), since \(\phi(x)=-(1-x)\log(1-x)\) is concave with \(\phi(0)=0\) so \(\phi(xy)\ge y\phi(x)\). This proves convexity by continuity also at the endpoint. Jensen in each independent variable proves the claim.

Put \(d=1-q\), \(d_0=7\cdot10^{-12}\). The check \(s h(d_0)>(1-d_0)10^{-10}\) gives \(0<d<d_0\). From
\(x(1-\log x-x)\le h(x)\le x(1-\log x)\), obtained by integrating \(1/(1-x)\) or using the log inequality, we have
\[
 \frac ue\ge s\frac{h(q^2)}{q h(q)}
 \ge 2s\left(1-\frac{\log 2+2d_0}{1+\log(1/d_0)}\right).
\]
Use \(1-q^2=(1+q)d\) and \((1+q)/q\ge2\). The last quantity times \(b+3c_L/4\) exceeds \(1+b+\delta\), as checked in `endpoints`.

## 4. Refinement and transfer between stages

For larger \(e\) choose a row whose closed interval \([l,r]\) contains this original entropy. Their union covers \([10^{-10},0.674]\), sufficient since \(e\le h(m)\le h(s)\). A row has an ordered grid from 0 to 1. For a forecast \(x\), choose the bracketing nodes with barycentric probabilities \(\pi_t\) of mean \(x\). Given its own past and current bit, assign each arm a private label \(t\) using probabilities
\[
 \pi_t t/x\quad\text{on omission},\qquad
 \pi_t(1-t)/(1-x)\quad\text{on presence}.
\]
Only possible branches are used. Draw the labels independently given joint past and current bits. Bayes' formula gives marginal label law \(\pi\) conditional on the arm's own past and posterior omission probability \(t\) conditional on the arm's own past and label. For a single return the arms are independent, including these labels. For labels \(x,y\) its state probabilities are
\[
 P_{xy}=(xy,x(1-y),(1-x)y,(1-x)(1-y)).
\]
The unconditional single label \(T\) has mean \(m\). Write \(e'=E h(T)\), \(\Delta=e-e'\). We have \(0\le\Delta\le E d(T)\), where \(d(t)\) bounds the entropy chord error on both adjacent intervals. For each interval use a tangent of \(h\) at any interior point of \((0,1)\). Its excess over the chord is affine and bounds the interpolation error by its larger endpoint value. The code takes the maximum of the adjacent bounds.

Let \(F'\) comprise \(F\) and all four labels. Denote the new table by \(J\) and put \(w'=E W(J),\ j'=E H(J)\). Conditioning gives \(w\ge w'\). Also \(j-j'\le4\Delta\). In the mutual information with the four labels, their entropy given \(F\) is at most the sum of the individual label entropies given each own past. Given \(F,D_i\), it splits exactly by construction. Each difference in the sum is \(\Delta\). Therefore
\[
 S_i\ge (1-2\alpha)w'+\alpha L_2-bj'+(3b-1)e'-(1+b)\Delta .         \tag{6}
\]

### Transferring a first history to the second draw

For the selected pair \(P\) let \(K\) consist of the selection indices and \(F'\), where the selection is uniform and independent of the first draw. The word pair law is unchanged and \(K\) determines \(P_{<i}\). At the second stage attach to each return a private copy of \(K\) sampled from its law given just that return's \((P_{<i},P_i)\). Use independent coins conditional on the two prefixes through \(i\). This is a local extension at a single site. Its marginal with either return's prefix is exactly the desired one. It makes no assumption about independence of the two histories conditional on a partial receipt.

This lifting is constructed separately at each site \(i\), so \(w_2'\) and \(j_2'\) are defined at that site; conditional on both extended histories, the second-stage return table \(J_2'\) retains the common-receipt support \(\{(0,0)\}\cup\{1,2,3\}^2\), so (8) applies to it. Let \(w_2'=E W(J_2')\) and \(j_2'=E H(J_2')\). Denote by \(P^K\) the four-state law of the selected pair's current bits given its own \(K\). Conditioning gives \(w_2\ge w_2'\). The same two-entropy argument used for the private labels gives
\[
 j_2-j_2'\le2\big(h_2-EH(P^K)\big),\qquad
 L_2\ge 2EH(P^K)+E[W(J_2')-H(J_2')].                                \tag{7}
\]
In detail, the joint entropy of the extensions given the two pasts is bounded by the sum of their separate entropies given the respective pasts. Given both pasts and both current states, the two kernels split. The difference of these sums is twice the information of one extension about its own current state given its past. This lifting step allows arbitrary extra information from the first table even though we enumerate just the projected pair at stage two.

## 5. The second-stage inequality

For four separately chosen *predictions* of the four output omission probabilities (four free numbers in \([0,1]\)), let \(g_{df}\) be the geometric mean of the four probabilities assigned to the actual outputs of cell \((d,f)\). For example the common zero cell uses four omission predictions. A tail cell \((a,b)\) with \(a,b\le2\) uses one omission and three presence predictions. Every other tail cell uses four presence predictions. These give six distinct patterns. By the nonnegativity of each bit divergence,
\[
 W(J)=\inf_g -\sum_{df}J_{df}\log g_{df}.
\]
We will use the equivalent tests
\[
 W(J)-H(J)\ge \sum J_{df}\log k_{df}\quad\text{for every }J
 \quad\Longleftrightarrow\quad
 \sum k_{df}g_{df}\le1\quad\text{for every prediction}.              \tag{8}
\]
For fixed predictions the minimum gap is \(-\log\sum k g\), by normalizing \(kg\) and applying the divergence inequality. Zero weights follow by restricting to their positive support, or by continuity of the sum test. Equal patterns can be merged by adding weights.

Rows of type L use (5) directly. A row of type H specifies positive \(A_0,C_0,A_1,C_1\), a parameter \(0<\rho<1/2\) and
\[
 t=(\rho,\rho,1-2\rho),\qquad v_*=\rho/(1+\rho),\qquad
 T_*=(v_*,v_*,1-2v_*).
\]
Take a collection of vectors with four entries in state order. It includes all generic vectors \((A_0,C_0 R)\) for arbitrary three-state laws \(R\), and one special vector \((A_1,C_1 T_*)\). For **any two** vectors \(u,v\) in the collection the test (8) holds with \(k_{df}=u_d v_f\).

Here are the proofs and checks for this assertion.

* For two generic vectors, at fixed \(z\) use (4) and minimize the tail divergence against the product of their normalized tails. The gap is at least \(-h(z)/4-2z\log A_0-2(1-z)\log C_0\), whose minimum is \(-\log(A_0^8+C_0^8)/4\ge0\).
* With one special vector, linearity of the sum test in the generic one reduces the latter to its three tail vertices. The vertices 1 and 2 are equivalent by permuting arms. For vertex 3, the only patterns are all omissions and all presences. The sum of their geometric means is at most 1 by arithmetic-geometric mean. Their coefficients are \(A_0 A_1\le1\) and \(C_0 C_1\le1\), both checked directly in `secondary` (and \(A_0 A_1\le1\) also follows from \(A_0\le1\) together with the special self-test at all-omission predictions). The reversed order (special on the left, generic on the right) is equivalent by transposing the table and permuting the four predictions.
* For the mixed vertex 1 and the special self-test, `secondary` rounds each of the six grouped weights strictly upwards to \(w_j/D_2^*\), where \(D_2^*=10^{38}\). The exact vector before rounding is
\[
 (u_0v_0,u_1v_1,u_1v_2,u_2v_1,u_2v_2,
       u_3(v_1+v_2+v_3)+(u_1+u_2)v_3).
\]
  It finds six positive integer reference masses \(R_j\) of sum \(N\). For each pattern \(j\), let \(J_j^*\) be the product of the four masses matching its output bits, computed by `products`. The acceptance tests are
\[
                 w_j^4 J_j^*\le (R_j D_2^*)^4 .
\]
  Indeed the reference predictions have \(g_j^*=(J_j^*)^{1/4}/N\). For any six-state law \(P_0\), the mean of the divergences of its four bits from these reference predictions is at most \(D_{\rm KL}(P_0\Vert R/N)\) by data processing. Therefore
\[
 W(P_0)-H(P_0)-\sum_j P_{0j}\log(w_j/D_2^*)
 \ \ge\ \sum_j P_{0j}\log\frac{R_j/N}{(w_j/D_2^*)g_j^*}\ \ge0 .
\]
  This proves (8). Iteration to find \(R\) has no convergence requirement.

Each first return has a binary flag, depending only on its ordered label pair, as specified below. Set \(I=1\) when both flags are 1 and \(I=0\) otherwise. For the history \(K\), write \(P^K=(p,(1-p)R)\) with \(p=p_{ab}\) for the selected indices. For \(I=0\) use the matching generic vector, and for \(I=1\) the special vector. Arbitrary \(R\) may be used at \(p=1\). Apply (8) at the second table with the vectors belonging to the respective histories. After averaging, each log term involves only one history and its own current state. Its conditional marginal given that history is \(P^K\). Thus (7) gives
\[
 L_2\ge 2E\big[h(p)+p\log A_I+(1-p)\log C_I
                -I(1-p)D_{\rm KL}(R\Vert T_*)\big].
\]
For the special case project \(Q_J\) to the selected two bits. Under \(t\otimes t\) the two omissions are independent with parameter \(\rho\). Given that the bits are not both omitted their three-state law is \(T_*\), since \(\rho(1-\rho)/(1-\rho^2)=v_*\). The zero cell contributes only when both bits are omitted. Data processing followed by conditioning on this event therefore gives
\[
 (1-p)D_{\rm KL}(R\Vert T_*)\le (1-z)D_{\rm KL}(Q_J\Vert t\otimes t).
\]
Writing \(\bar p=z+\frac14\sum_{a,b\in\{1,2\}} J_{ab}\), the usable bound becomes
\[
 \begin{split}
 L_2&\ge 2w'+E\mathcal G(J),\\
 \mathcal G(J)&=2\bar p\log A_I+2(1-\bar p)\log C_I
            -2I(1-z)D_{\rm KL}(Q_J\Vert t\otimes t).
 \end{split}                                                         \tag{9}
\]
The extra term can be positive even at a constant single-arm forecast. The generic vectors prevent an uncontrolled cost when the projected tail is far from the special reference.

## 6. Reduction to the primary certificate

For an L row set \(c=c_L,\ a=0,\ \mathcal G=0\), with flags and \(\kappa\) zero. For an H row set \(c=1,\ a=\alpha\). Put \(B=b/c\), \(d_*=(3b-1)/c\). In (6) apply (5) with \(w\ge w'\) or (9), as appropriate. We get
\[
 S_i/c\ \ge\ E[W(J)-B H(J)+a\mathcal G(J)]+d_* e'-(4B-d_*)\Delta .   \tag{10}
\]

For each ordered pair of labels the row assigns a positive four-vector \(x\), an effective tag \(f_x(d)\) on each state with \(f_x(0)=0\), and a flag \(b_x\). The same rule applies to both returns. Denote the two vectors by \(x,y\) in the following table inequality. Define \(\psi=(0,1/4,1/4,-3/4)\), \(I=b_x b_y\), and \(\kappa\ge0\). The required pointwise statement is
\[
 W(J)-B H(J)+a\mathcal G(J)\ \ge\
 \sum_{df}J_{df}\big[B\log(x_d y_f)+B f_x(d) f_y(f)
                          +\kappa I\psi_d\psi_f\big].                  \tag{11}
\]
Here and below \(f\) as a cell index ranges over the four states.

The tag and the flagged state feature each have a nonnegative product expectation. Indeed, including the fresh independent coins on each side, the two complete returns are iid given the **whole** \(Z\). For either feature \(F_0\) formed from one return,
\[
 E[F_0(A)F_0(A')]=E[(E[F_0(A)\mid Z])^2]\ge0.
\]
This assertion is used only after integrating the table including pasts, current states and labels. In particular the features need not have positive products at individual histories.

Now write \(x(t_1,t_2)\) for the assigned vector on label pair \((t_1,t_2)\). The log expectation in (11) is \(2B E[P_{T_1T_2}\cdot\log x(T_1,T_2)]\) for independent labels of the single-arm law. The direct check `checkrow` verifies for each node pair \(t_1,t_2\)
\[
 \begin{split}
 &2B P_{t_1t_2}\cdot\log x(t_1,t_2)
   +\tfrac12 d_*[h(t_1)+h(t_2)]
   -\tfrac12(4B-d_*)[d(t_1)+d(t_2)]\\
 &\ge \delta r/c + C(t_1,t_2)+C(t_2,t_1),\\
 &C(x,y)=a_x(y-s)+f_x^*(h(y)+d(y)-l)+g_x^*(r-h(y)).
 \end{split} \tag{12}
\]
The three arrays of prices \(a_x,f_x^*,g_x^*\) are nonnegative. Each bracket in \(C\) has nonnegative mean over the second independent label, since \(m\ge s\), \(e'+Ed(T)\ge e\ge l\) and \(e'\le e\le r\). The chord estimate in Section 4, (10) and the expectation of (12) prove (3), since \(\delta r\ge\delta e\).

## 7. Vertex mixing with two entropy coefficients

It remains to prove (11). A vertex is a positive vector \(x^k\), a scalar \(\sigma_k\) and a binary flag. Either orientation is allowed by exchanging entries 1 and 2. Each assigned vector is a mixture \(x=\sum_k \lambda_k x^k\) of a single flag, \(\lambda_k\ge0\), \(\sum_k\lambda_k=1\). Its tag for \(d>0\) is
\[
 f_x(d)=\sum_k \lambda_k x^k_d\sigma_k/x_d .
\]
The tag at zero is always zero. The second vector uses independent algebraic weights \(\nu_j\). For fixed flags put \(\beta=B-2a I\), so \(1/2<\beta\le B<1\) and \(B>3/4\).

Define the following cell weights, omitting terms multiplied by zero on L rows,
\[
 \begin{split}
 k_0&=x_0 y_0 A_I^{-2a/B},\\
 \beta\log k_{df}&=B\log(x_d y_f)+B f_x(d)f_y(f)+\kappa I\psi_d\psi_f\\
 &\quad-2a\log C_I-\tfrac a2\mathbf{1}_{d,f\in\{1,2\}}\log(A_I/C_I)
                   -2a I\log(t_d t_f),\qquad d,f>0 .
 \end{split}                                                         \tag{13}
\]
Expand \(H(J)=h(z)+(1-z)H(Q_J)\) and the divergence in (9). The tail divergence contributes \(+2aI(1-z)H(Q_J)\) and \(+2aI(1-z) E_{Q_J}\log(t_d t_f)\) on the left. The coefficient \(a/2\) in (13) comes from averaging the four output omissions. Thus (11) is equivalent to
\[
 W(J)-B h(z)-\beta(1-z)H(Q_J)
 \ \ge\ B z\log k_0+\beta(1-z)\sum_{df>0} Q_{J,df}\log k_{df}.        \tag{14}
\]
For a fixed prediction, minimize the difference first over the tail distribution, then over \(z\). Normalizing the tail weights \(k_{df}g_{df}^{1/\beta}\) and then the two resulting binary weights as in (8) gives the equivalent test
\[
 k_0 g_0^{1/B}+
 \left(\sum_{df>0} k_{df}g_{df}^{1/\beta}\right)^{\beta/B}\le1
 \quad\text{for every prediction}.                                   \tag{15}
\]

The left side is monotone and convex in \((k_0,(k_{df}^{\beta/B})_{df>0})\). The tail term is the \(\ell^{B/\beta}\) norm of \((k_{df}^{\beta/B}g_{df}^{1/B})\). This power is essential for mixing. At a fixed tail cell, take algebraic probabilities \(\lambda_k x_d^k/x_d\) and \(\nu_j y_f^j/y_f\). Under their product the mean of \(\sigma_k\sigma_j\) is \(f_x(d)f_y(f)\). In (13) after raising to \(\beta/B\), the cell weight is \(x_d y_f\exp(f_x(d)f_y(f))\) times a fixed factor. Jensen for the exponential bounds it from above by the mixture of the corresponding powered vertex weights with coefficients \(\lambda_k\nu_j\). At cell zero there is equality by bilinearity. The flags are fixed under each mixture. Convexity in the indicated variables proves (15) from the vertex cases. Arm swaps simply permute the four predictions and the tail cells, and exchanging the two vertices transposes the table. Only unordered vertex pairs in the base orientations are required.

## 8. The continuous check for a vertex pair

For equal output patterns add the tail weights \(k_{df}\) before applying (15). This is exact in the sum in (15). Thus there are five tail groups, the four singleton-output patterns and the residual all-presence group. Use upper bounds \(k_0,k_1,\ldots,k_5\) for these six weights from now on. By monotonicity it suffices to prove (14) for this six-state problem with any distribution \((z,(1-z)p)\).

One shortcut follows from (4). Maximizing the tail entropy plus mean log weight gives \(\log\sum_{j=1}^5 k_j\). Then maximize the remaining binary expression. A sufficient condition is
\[
 k_0^{B/(B-3/4)}+\left(\sum_{j=1}^5 k_j\right)^{\beta/(B-3/4)}\le1.
\]
The program uses the floors of the two exponents. If that test passes both bases are at most 1, so increasing either exponent preserves it.

### Conditional tail contraction

For the remaining cases fix a positive reference \((r,(1-r)R)\), \(0<r<1\), on the six patterns. Use its four predictions, so \(g_j\) now denotes their geometric mean for pattern \(j\). For each output \(j=1,\ldots,4\), applying data processing to the joint variable \((\mathbf{1}_{\text{zero cell}},\text{output bit }j)\) bounds its bit divergence by
\[
 D_{\rm bin}(z\Vert r)+(1-z)D_{\rm bin}(p_j\Vert R_j).
\]
Here \(D_{\rm bin}\) denotes divergence of Bernoulli variables. The tail itself satisfies
\[
 \sum_{j=1}^5 D_{\rm bin}(p_j\Vert R_j)\le2D_{\rm KL}(p\Vert R).     \tag{16}
\]
For completeness consider \(F(p)=\sum_j[p_j\log p_j-(1-p_j)\log(1-p_j)]\). Its Hessian in the interior is diagonal with entries \((1-2p_j)/(p_j(1-p_j))\). On a tangent vector \(v\) of sum zero, these are harmless unless one probability, say \(p_1\), exceeds \(1/2\). For \(x<1/2\) put \(f(x)=x(1-x)/(1-2x)\). Since \(f(x)/x\) increases, \(\sum_{j>1}f(p_j)\le f(1-p_1)\). Weighted Cauchy gives
\[
 \sum_{j>1} v_j^2/f(p_j)\ge v_1^2/f(1-p_1),
\]
exactly canceling the possible negative contribution. Hence \(F\) is convex on the simplex. Its tangent remainder at \(R\) is
\(D_{\rm KL}(p\Vert R)-\sum_j(1-p_j)\log((1-p_j)/(1-R_j))\), since the linear terms cancel. Nonnegativity gives (16), with boundary cases by continuity.

Subtract the mean of the four bit divergences from their mean reference cross entropy. Dropping the fifth nonnegative divergence from (16) gives
\[
 W\ge-\sum_j J_j\log g_j-D_{\rm bin}(z\Vert r)
                              -\tfrac12(1-z)D_{\rm KL}(p\Vert R).
\]
Insert this into (14), writing the two negative entropy terms with reference log probabilities plus the corresponding divergences. Drop \((\beta-1/2)(1-z)D_{\rm KL}(p\Vert R)\ge0\). The gap in (14) is at least
\[
 \begin{split}
 zY+(1-z)T-(1-B)D_{\rm bin}(z\Vert r),\\
 Y=B\log(r/k_0)-\log g_0,\qquad
 T=B\log(1-r)+\min_{1\le j\le 5}\{\beta\log(R_j/k_j)-\log g_j\}.
 \end{split}                                                         \tag{17}
\]
This is concave in \(z\) for fixed reference. On \([i/d,(i+1)/d]\) the program takes \(r=(2i+1)/(2d)\) and a single positive rational \(R\). Proving (17) nonnegative at both endpoints proves it on the entire interval. `check6` begins at \([0,1]\), and each unsuccessful interval splits into both dyadic children. The depth guard causes failure, never acceptance. Thus a successful return supplies a complete cover even when the gap has competing minima.

## 9. Integer implementation and data format

The witness file `cert/c6_v4_rows.json.gz` is a gzip-compressed JSON array of 64 rows (pinned by SHA-256 in `verify.py`). Reading it is purely data parsing; there is no executable payload. Each row is
```
[L, U, nodes, prices, vertices, mixes, tags, flags, mode, kap, r0, A, C]
```
The units are \(10^{-12}\) for the two entropy endpoints and the A and C arrays, \(10^{-13}\) for nodes, \(10^{-16}\) for prices, vertex entries, mixture coefficients and tags, \(10^{-6}\) for \(\kappa\), and \(10^{-10}\) for \(\rho\) (field `r0`). Flags and indices are unscaled. There are three price arrays in the order of (12). The mix records run through node indices \(i\le j\) in lexicographic order. Alternating entries are oriented vertex indices and weights. Index \(2k\) denotes vertex \(k\), \(2k+1\) its swap. A reversed node pair uses the swapped vector with the same vertex weights, flag and tags. At equal indices use the stored orientation. This convention is sufficient because the log expectation is invariant under simultaneous swaps of state probabilities and prices.

* `exact_run` checks the data types, coverage and end bound. The rows are reordered for scheduling only after checking the contiguous endpoints. `checkrow` checks the grid, positive vertices, simplex mixtures, common flags, and the price tests. In (12) it uses lower bounds for positive entropy terms on the left, upper bounds for the errors, and upper bounds for each price expression on the right. The cross entropy with the chosen tangent point is rounded up in the chord test. The probability numerators in state order have denominator \(10^{26}\). The common denominator of a mixed vector is \(10^{32}\).
* For each row `tablecheck` checks every unordered vertex pair once. The two passes for H separate the products of flags 0 and 1. In `factors` and `check6`, the local integers named `B,T,N` give the rational coefficients \(B,\beta\) as \(\texttt{B}/\texttt{N},\texttt{T}/\texttt{N}\). They are \((3112,3112,3964)\) for L and \((778,778-72 I,1000)\) for H. They all have \(4\mid\texttt{N}\).
* In L the single-vertex factors are the entries themselves. In H they are upper bounds for
\[
 x_0 A_I^{-a/B},\qquad
 \exp\big((B\log x_d-a\log C_I-2a I\log t_d)/\beta\big),\quad d>0 .
\]
  Negative log coefficients are handled with lower logs and the appropriate sign, using reciprocals for positive coefficients. The other multipliers are
\[
 \exp(B\sigma_k\sigma_j/\beta),\qquad
 \exp\left(\frac{-(a/2)\mathbf{1}_{d,f\in\{1,2\}}\log(A_I/C_I)+\kappa I\psi_d\psi_f}{\beta}\right).
\]
  The three cases for \(16\psi_d\psi_f\) are \(1,-3,9\). The \(\kappa\) conversion to log units is exact since \(10^6\mid10^{21}\). Products are combined with upward division to the common denominator \(10^{38}\), including addition over the five residual cells in the last entry. These are precisely upper bounds for (13). The zero cell has neither tag nor state term.
* In `segment` the five reference integers are strictly positive, normalized by their sum. Their floating point origin is irrelevant. The four omission masses are the zero mass plus the respective singleton masses. The products of four matching masses over the fourth power of the total give \(g_j^4\). The quantities `y,t` bound \(Y,T\) of (17) from below in units of \(1/(\texttt{N}\cdot10^{21})\). `binary_penalty` bounds \(d D_{\rm bin}\) from above at both endpoints using negative lower logs of reciprocal likelihood ratios, omitting zero terms. The endpoint comparisons clear the remaining integer denominators. The floating point screen in `check6` can skip a proposed reference and force subdivision. It cannot approve an interval.
* The separate secondary test uses fourth powers only in its final comparison. Positivity of the three entries of \(t\) follows from \(0<\rho<1/2\), checked directly on the integer field `r0`. Validity of the special vector requires the stated bound also on \(v_*\), which `secondary` tests.

### Directed logs

Take \(U_0=10^{21}\). For \(1\le a/b\le2\), put \(x=(a-b)/(a+b)\le1/3\). Integrating the geometric series gives \(\log(a/b)=2\sum_{j\ge1,\ j\ {\rm odd}}x^j/j\). The function `reduced_log` floors each successive scaled power by multiplying by \(x^2\). Its error is at most \(1+1/9+\cdots=9/8\) units per power, including the initial floor. The 25 doubled divisions through exponent 49 lose at most \(50(1+9/8)\) units including those errors. The tail costs at most \(2U_0/(51\cdot3^{51}(1-1/9))<1\) unit. Thus 150 units safely bound the shortfall, in particular for \(\log 2\).

For general positive integer ratios write \(a/b=2^k v\), \(1\le v<2\), by integer shifts. When \(k<0\), `log_lo` and `quicklog` add \(150k\) units to the estimate including \(k\) times the lower log of two. The sign makes this a lower bound. The fast version writes \(v=(j/4096)(1+t)\) with \(j=\lfloor4096v\rfloor\) and \(0\le t\le1/4096\). It takes a lower log of the left endpoint, rounds \(t\) down, and evaluates the increasing lower polynomial
\(t-t^2/2+t^3/3-t^4/4\) downwards. Its derivative is \((1-t)(1+t^2)\), and the lower bound follows from the alternating series. Upper logs use the negative lower log of the reciprocal. Entropy bounds in `hb` use the same rule for each summand.

For \(y\) in log units, `upper_exp` accepts an integer \(p\) only if \(\texttt{quicklog}(p,10^{19})\ge y\), or exactly \(p=10^{19}\) when \(y=0\). Thus \(p/10^{19}\ge\exp(y/U_0)\). All rational exponents fed to it have been rounded up by integer ceiling division, also for negative arguments. The proof does not require correct rounding from the system exponential or logarithm.

This completes the proof of (11), (3), (1), and the claimed bound, subject to the finite checks in the file.

## 10. Independent full-word audit

The audit works with integer weights on complete words, using the least significant bit first in the prefix calculations. It does not simulate draws. The law for each layer is computed as follows. For ordered input weights \(n_{xy}\) of total \(N\), set \(n_z=\sum_{x\cup y=z} n_{xy}\), and let \(L\) be the lcm of the positive receipt weights. Return quadruples sharing receipt \(z\) have integer weights
\[
               n_{xy} n_{uv} L/n_z
\]
of total \(NL\). This formula is checked atom by atom, together with the return marginal, a signed conditional square on full words, the equality of all four selected-pair laws, and the swap symmetry. The second layer takes this exact selected-pair law as input. This projection is exactly the input in Section 1. It avoids the need to expand unobserved arms in a second posterior draw. Each atom count is the sum over the two enumerations.

For a second check on the bookkeeping, at cut \(i\) let \(C_i\) denote the conditional mutual information between the two return pasts given the receipt past. Expanding conditional entropies gives
\[
 C_i=2H(R_{<i})-H(T_{<i})-H(J^*_{<i}),\quad
 C_{i+1}-C_i=2h_R-H(T_i\mid T_{<i})-j_R .
\]
The first and last cuts have \(C=0\) by triviality and by independence conditional on the entire receipt. The auditor computes the first expression and separately sums the direct log likelihood ratio for each past pair against the conditional product law. It projects the current state and past back to the input and checks its integer marginal. It checks the chain sums, (2), (4), (5), and the transfer lower bound for a fixed reference using \(\rho=3/8\). For that bound both first returns are always marked special. The KL loss to the fixed product tail is compared with each projected loss. With \(h_1=2e\) the audit also checks the decomposition
\[
 \begin{split}
 &(1-\alpha)H(U)+\alpha H(V)+bH(Z)-(1+b)H(X)-\sum_i S_i\\
 &\qquad=(1-2\alpha)\left(H(U)-\sum_i w\right)
                 +\alpha\left(H(V)-\sum_i w_2\right).
 \end{split}
\]

For sites meeting the omission cap and for the additional nonclosed tests, `replay` independently reconstructs the first tables by grouping full words again. At positive entropy covered by a row it enumerates the four private labels with integer kernels. It tests their posterior means, normalization, \(j-j'\le4\Delta\), the applicable second-layer bound, the table inequality at the observed tables, and the signs of the two integrated square terms. It computes the expected log prices again from a product of the independently reconstructed one-arm label marginals. Ineligible family sites need not obey (3). They still enter the full-word and two-layer accounting. The word audit uses a separate four-bit product law with exact omission probabilities \(9/25,9/20,27/55\) at \(Z,U,V\) and checks every individual word mass.

The family enumeration loops over all subsets of the 16 labelled words, keeps size at least two, and tests membership of every pairwise OR. There are 4,943 such families. The 31 additional tests include disjoint supports, rare branches with weights as small as one against \(10^{12}\), laws with the top word removed, and laws at the exact claimed frequency. Six additional prefix examples in that count have lengths 5, 8 and 13. Every support failure and frequency cap is checked from the input. For every nonclosed test the actual word inequality (1) is checked with a directed lower bound on the output side and upper bound on the input side, including for the tests between \(1-s\) and \(C_*\). This last extension is an observation on those finite examples.

Probability enumerations are exact. The word audit uses directed integer intervals (`Span`) for log expressions, with endpoints in units of \(10^{-21}\). An interval for \(\log(a/b)\) uses \(\texttt{quicklog}(a,b)\) and \(-\texttt{quicklog}(b,a)\). Interval arithmetic rounds divisions outwards and uses all four endpoint products for multiplication. There is no numerical tolerance. For identities, `agree` requires enclosure intersection. For redundant intermediate comparisons, `ge` rules out incompatible intervals by testing the left upper endpoint against the right lower endpoint. Overlap alone does not prove an equality or a sign. The derivations above establish those statements. The universal certificate never uses these compatibility tests. In addition to its exact mass tests, the audit requires the **lower** endpoint to dominate the **upper** endpoint for (11) at every replayed table, for the integrated price bound on eligible replayed sites, and for (3) on every eligible site of positive entropy. The final nonclosed checks use this same strict direction.

## 11. What changed at the old obstruction, and present limits

### A direct lift at the old split

Let \(m=3/5\), \(p=m^2\), \(v=m/(1+m)\), \(z=0.34775\), \(a_*=(1-p)/(1-z)\). Consider a local split with zero-cell probability \(z\) on mass \(a_*\) and 1 elsewhere. Its nonzero tail is an independent product with each tail vector \((v,v,1-2v)\). It matches the independent single-return law. Write \(q=z+(1-z)v^2\). The first output entropy bound is \(w=a_*h(q)\). Since one return has entropy \(2h(m)=h(p)+(1-p)H(t)\), the joint entropy is \(j=a_* h(z)+4h(m)-2h(p)\). Both \(w\) and \(4h(m)-j\) are strictly below \(h(m)\), as checked by `endpoints`.

Equation (9) with both returns flagged, \(\rho=v\), has zero divergence charge. The mean omission is \(\bar q=p+(1-p)v^2\). With \(A_1=0.957424289\), \(C_1=1.040805996\), the checker proves admissibility and verifies
\[
 a_* h(q)+b[2h(p)-a_* h(z)]
 +2\alpha[\bar q\log A_1+(1-\bar q)\log C_1]>(1+b+\delta)h(m).
\]
This is how the new layer defeats the former split even before optimizing prices.

### Two distinct limits

On an input word with iid coordinates of omission probability \(m\), each of the three output words \(Z, U, V\) individually has iid coordinates with omission probabilities
\[
 p=m^2,\qquad q=p+(1-p)(m/(1+m))^2,\qquad
 r=q+(m-q)^2/(1-q).
\]
Indeed the posterior factorizes over sites. On a nonzero receipt the single-arm conditional omission probabilities are \((m-p)/(1-p)\) and \((m-q)/(1-q)\), respectively. At frequency **0.400039**, (1) fails even with \(\delta=0\) at the fixed weights in this proof. This is certified on one bit. Moving far beyond the bound requires a change to the inequality or the weights.

There is a separate obstruction to all nonnegative \(b\) and \(0\le\alpha\le1/2\) in the local relaxation containing the following data. Take \(m=1-0.40229\), \(z=0.34341828\), and define \(p,v,a_*,q\) as in the old split. Keep the same first-table construction. Let the projected past reveal the split. Within a bucket give the second returns the law of two independent projected states conditional on their common receipt bit. This yields \(j_2=2h_2-w\) in the averaged local notation. In the nontrivial bucket each projected arm has conditional omission \(v/(1+v)\) on a nonzero receipt, so \(w_2=a_* h(r)\) with \(r=q+(1-q)(v/(1+v))^2\). Then
\[
 S_i=(1-\alpha)a_* h(q)+\alpha a_*h(r)-h(m)
                   +b[2h(p)-a_*h(z)-h(m)] .
\]
The coefficient of \(b\) is strictly negative. The intercept is strictly negative at both endpoints of the allowed \(\alpha\) interval. These three strict signs are checked by directed logs. With constant forecasts the first table has the requisite one-return law and nonnegative state squares, by mixing product laws conditional on the bit. The second table also has these conditional squares. The example is a local relaxation allowing the projected history to know the bucket. No claim is made that such histories can arise from a common word law. In particular this does not bound the conjecture from above.

### A closer ceiling for the particular transfer estimate

For the fixed \(b,\alpha\) used here the combination of (9) and (10) has a much nearer obstruction at
\[
                              c_0=0.40001230 .
\]
It applies to the averaging step even if we replace the grid by arbitrary independent private label channels of the stated kind and allow arbitrary choices of the special parameters and flags as functions of the labels. It concerns parameters held fixed across the two buckets at given labels. A history-dependent choice distinguishing the buckets could evade this argument.

Take the same two first tables at \(m=1-c_0\), now with \(z=0.34632\), \(p=m^2\), \(v=m/(1+m)\), \(a_*=(1-p)/(1-z)\), \(q=z+(1-z)v^2\). Let
\[
 x=z+(1-z)v,\qquad \bar q=p+(1-p)v^2,\qquad
 \bar r=\bar q+(1-\bar q)(v/(1+v))^2 .
\]
Here \(x\) is the single-arm omission rate in the nondeterministic bucket. The average first table is **exactly** the one-site iid posterior table, with zero-cell mass \(p\) and the same independent tail. The single-arm forecasts before the bucket is given are constant \(m\). This example tests the local proof by averaging (11) over a formal mixture of tables. It requires no realization of the bucket by actual word pasts. The one-return and conditional-square steps still hold because after averaging the table is the iid table, even with the private labels attached by the same kernels.

Compare two experiments with these current states and labels. The split experiment conditions on the bucket. The pooled one ignores it. Write \(w_s=a_*h(q)\), \(w_p=h(\bar q)\) for the corresponding first output bounds, and let \(d_s,d_p\) denote their respective decreases from conditioning also on all four labels. The expectation of \(\mathcal G\) in (9) is the same in the two experiments. Indeed, at fixed labels the normalized tail is unchanged by revealing the bucket whenever the tail has positive mass. The other bucket has zero tail mass. The remaining dependence in (9) is affine in the table. The pooled law is actual iid, so (9) there gives
\[
 E\mathcal G\le h(\bar r)-h(\bar q)+2d_p .
\]
In the split experiment the refinement inequality on \(j\) gives \(j-j'\le4\Delta\) by the same separate-label entropy argument, now using unconditional label entropies as upper bounds. Consequently the right side of (10), in H mode with \(c=1\), is at most
\[
 a_*h(q)+\alpha[h(\bar r)-h(\bar q)]+b[2h(p)-a_*h(z)]-(1+b)h(m)
       +2\alpha d_p-d_s .                                           \tag{18}
\]
This upper bounds the expression from which the pointwise proof must derive \(\delta h(m)\). In L mode one can omit the positive pooled entropy difference and use \(c_L w'\le w'\) in the unscaled score.

Here is a uniform bound \(d_s\ge2\alpha d_p\). Write \(I_y\) for the information from one private label about its own input bit under omission prior \(y\). This is concave in the prior, being entropy of the output minus mean conditional entropy, and vanishes at both extreme priors. Hence
\[
 I_x\ge \min(x/m,(1-x)/(1-m)) I_m .
\]
Also \(d_p\le 4I_m\), by the joint information bound for four private channels. In the nondeterministic bucket, let \(u\) be the posterior single-arm omission probability given its own label. For a selected arm the conditional probability of a cross-omission changes from \(q\) to \(qu/x\). This uses the fact that the private label depends only on the arm bit and a constant forecast, and cross-omission requires this arm to omit. The binary divergence satisfies
\[
 D_{\rm bin}(qu/x\Vert q)\ge 2(q/x)^2(u-x)^2,\qquad
 D_{\rm bin}(u\Vert x)\le (10/3)(u-x)^2.
\]
For the first bound the second derivative in the first argument is at least 4. For the second, divide by \((u-x)^2\). The Taylor integral remainder is the integral from 0 to 1 of
\((1-t)[1/(x+t(u-x))+1/(1-x-t(u-x))]\). It is convex in \(u\) and bounded by its endpoint maximum, with endpoints \(-\log(1-x)/x^2\) and \(-\log x/(1-x)^2\). The checker bounds both. Averaging over the label and using even just one selected arm in each output gives
\[
 d_s\ge a_*\tfrac35(q/x)^2 I_x
 \ge a_*\tfrac3{20}(q/x)^2\min(x/m,(1-x)/(1-m))d_p
 \ge 2\alpha d_p .
\]
If using different channels for the arms, average the two selected-arm bounds, then average over the four selections. This replaces \(I_m\) by the mean of the four informations. The actual grid uses one common channel.

The checker verifies the first four terms on the right of (18) sum to a strictly negative number by directed logs. This rules out the fixed transfer estimate at \(c_0\) even with zero demanded slack. It is an obstruction to the estimate, not to (1) itself.

For clarity the small product amplification in Section 1 cannot bypass this ceiling from a raw cap \(c'\) between \(0.4\) and \(c_0\). Write \(F(c')\) for the first four terms in (18) as the input frequency varies, keeping \(z\) fixed. Throughout this interval direct substitution gives
\[
 0.5999<m\le0.6,\quad 0.591<x<0.592,\quad 0.438<q<0.439,\quad
 a_*>0.979,\quad 0.449<\bar q<\bar r<0.492 .
\]
The information bound persists since \(-\log(0.591)<0.53\), \(-\log(0.408)<0.9\) (use the first six terms of the exponential), and \(0.979(3/20)(0.438/0.592)^2(0.591/0.6)>0.072\). Also \(F'(c')>-2.5\). To check this, \(a_*'[h(q)-b h(z)]\ge0\), \(|q'|<0.2\), \(|\bar q'|,|\bar r'|<2\), and the last two derivatives are negative by the formulas for the union probabilities. In detail \(p'=-2m\), \(v'=-1/(1+m)^2\), and differentiating \(P+(1-P)t^2\) gives \((1-t^2)P'+2(1-P)tt'\). This bounds \(|\bar q'|<1.5\) and \(|\bar r'|<2\). Use \(h'(y)\le (1-2y)/y\) below \(1/2\). The maximum possible negative derivative contributions sum to at most
\[
 0.2(0.284)+2\alpha(0.23)+4b(0.6)(0.786)+(1+b)(0.5)<2.5 .
\]
Finally \(h(c')\ge\log 2-4(c'-1/2)^2>0.62\), by bounding divergence to the fair bit using \(\log t\le t-1\) and \(\log2\ge2/3\). Therefore any slack obtained this way satisfies \(\delta h(c')\le F(c')<2.5(c_0-c')\), and
\(c'(1+\delta/(1+b))<c_0\) since \(2.5\cdot0.401<(1+b)0.62\). The certified result is within \(1.26\cdot10^{-6}\) of this specific ceiling.

### Why I did not use the positive causal pair

There is a global masking counterexample to a prescribed-order causal coupling with joint omission probability \(xy+\theta x(1-x)y(1-y)\) for the two own-past omission forecasts. Fix \(0<\theta\le1\) and \(c=2/5\). Use independent Bernoulli presence bits of rate \(c\) for a prefix of length \(n\) of the input. Put \(v=c+\theta c(1-c)^2\) and \(t=(c+v)/2\). An all-one prefix is active. Give it a suffix of \(L\) fresh iid bits of rate \(c\). Other prefixes of empirical mean at least \(t\) get an all-one suffix (a mask). Remaining prefixes get an all-zero suffix. Active probability is \(a=c^n\). The suffix bit frequency is at most \(1/(4n(t-c)^2)+a\) by Chebyshev, below \(c\) for large \(n\).

In the causal first pair the prefix pairs are iid, and given one active prefix the other has rate \(v\). It fails to be a mask with probability at most \(\epsilon=1/(4n(v-t)^2)+v^n\). Thus \(H(Z)\le 2n\log2+2a\epsilon L\log2\), by conditioning on both prefixes. To bound the first cross-union, call the all-one receipt word the star. Given just the all-one receipt prefix, either return arm has iid prefix rate \(u=1/(2-v)\), because a prefix union bit is present with probability \(2c-cv\). Here \(t<u<1\). The conditional probability of a nonmask is at most \(\eta=1/(4n(u-t)^2)+u^n\) per arm. Both masks imply a star. Hence conditional on the whole star each arm is a nonmask with probability at most \(\epsilon'=\eta/(1-2\eta)\) when \(2\eta<1\).

An active selected arm with a non-star receipt has probability at most \(a\epsilon\), since a mask in its own return forces a star in that case. For a star, independence of the two returns given the receipt bounds the joint probability of that active arm and the opposite selected arm being a nonmask by \(a\epsilon'\). Unless one selected arm is active and the other a nonmask, their suffix union is determined by the four prefixes. Thus
\[
 H(U)\le4n\log2+2a(\epsilon+\epsilon')L\log2,\qquad
 H(X)\ge aLh(c).
\]
Taking \(L=n^2 5^n\) gives both output-to-input ratios tending to zero. The checker also verifies rational bounds making each ratio less than \(1/20\) at \(\theta=1/2,n=100000\), using \(c^n,v^n,u^n\le1/n\) from \(c<v<u\) and \(u^{10}<1/2\). This obstruction concerns a prescribed order and the two outputs \(Z,U\) on general laws. It leaves room for adaptive orders or assumptions specific to uniform closed supports.

## 12. Scope

The proof establishes a strict improvement past two fifths. The weights were selected by numerical exploration. Their global optimality and a bound of 0.405 remain open here. The universal inequality uses the true two-stage law, while the second limitation in Section 11 concerns a relaxation. A useful remaining question is whether a projected past can know the split while satisfying the simultaneous cross-site constraints on all the pasts. Resolving that would go beyond the pointwise certificate used here.

## 13. Reproduction record

The released checker `verify.py` has SHA-256 `cbacdc5e1c7ca634a00498b03dd8358bef90087f1f38ed238ddea865d5ee99f5`, and the pinned certificate `cert/c6_v4_rows.json.gz` has SHA-256 `27d0e59f14335cdd9de9b8fddb8549d75a5ab748939c0d7ecb05077c3acdf815` (decompressed JSON SHA-256 `911ad6c175f84f952ba76326c0a5a40f8e3ad61483a3d0d5f62a829dc3e878b6`). There are 43 L rows and 21 H rows. On Python 3.9 the command in the introduction returned the following lines, with shell exit status 0.

```text
Low entropy and old split lift PASS
Fixed-weight iid, transfer, two-table and causal obstructions PASS
Integer certificate PASS | bands 64 | vertex pairs 3412087
Labelled n=4 4943 PASS | two-stage atoms 12622300
Nonclosed adversaries 31 PASS | two-stage atoms 15226
Product, label replay and full-word checks PASS
Exact proof PASS | C_6 >= 3556098190011/8890000000000  > 0.4000110449
```

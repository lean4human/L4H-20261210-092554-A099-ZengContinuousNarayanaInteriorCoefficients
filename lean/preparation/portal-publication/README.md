# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Positive formulas for the interior coefficients of continuous Narayana Hankel minors

## Original statement

    Give an explicit finite sum of nonnegative real terms for the interior coefficients of the normalized arbitrary-order Hankel minors of the continuous Narayana sequence and all of its associated Jacobi tails.
    
    For the data below, put $P_n=(L_{\lfloor n/2\rfloor+1}^{\,n})_{00}$, where $L_d$ is the finite Jacobi matrix defined in the assumptions. Set
    $$
    D_{I,J}(X)=\det[P_{i_a+j_b}]_{0\le a,b<k},\qquad
    c=\binom{k}{2},\qquad
    N=\sum_a i_a+\sum_b j_b .
    $$
    Obtain $F_{I,J}$ by omitting terms of $D_{I,J}$ of degree below $c$ and lowering the remaining degrees by $c$. Theorem 4.1 gives $D_{I,J}=X^c F_{I,J}$ and $\deg F_{I,J}=N-2c$. The interior degrees are the integers $q$ with $0<q<N-2c$.
    
    The Lean target specifies a determinant-free formula that also covers the endpoints. Its finite list $\mathcal T$ consists of degree–weight pairs $(d,w)$ from the following choices. In multiplying lists, add degrees and multiply weights over all pairs of occurrences. Retain repeated contributions.
    
    1. Put $M=\max(i_{k-1},j_{k-1})$. Choose a $k$-element height set $K$ in $\{0,\ldots,\min(i_{k-1},j_{k-1})\}$ with degree $\sum_{h\in K}h$ and weight $\prod_{h\in K}\prod_{a=1}^h b_a$.
    2. Independently choose chains of $k$-element sets from $I$ to $K$ and from $J$ to $K$, with $M$ transitions and all indices in $\{0,\ldots,M\}$. For transition $p=1,\ldots,M$, the first $M-p$ coordinates form an identity block. Reject mismatched selections there and delete matched pairs. Translate the remaining indices down by $M-p$. If row $0$ is selected, require column $0$ and delete that pair. Translate each remaining row down by one.
    3. Peel the translated row and column sets in increasing order. If their minima differ by more than one, reject the choice. If they differ by one, remove both minima. An upper entry contributes $(0,1)$ and a lower entry at row $x$ contributes $(1,b_x)$. If the minima coincide, remove the maximal common consecutive initial run and use the interval list for that run. When both sets are empty, the contribution is the unit pair $(0,1)$.
    4. For an interval of length $n$ starting at $s$, include the reference pairs $(v,e(n,v))$ for $0\le v\le n$. Also allow the choice of a first defect edge $s+i+1$ with $0\le i<n-1$. Multiply $(1,a_{i+1}-b_{s+i+1})$ by the length-$i$ reference list and the interval list starting at $s+i+2$ with length $n-i-2$. This gives the finite expansion by disjoint defect edges. The empty interval has the unit pair $(0,1)$.
    
    Prove that each $(d,w)\in\mathcal T$ has $d\ge c$ and $w\ge0$, and that for all nonnegative integers $\ell,q$,
    $$
    [X^\ell]D_{I,J}=\sum_{\substack{(d,w)\in\mathcal T\\d=\ell}} w,\qquad
    [X^q]F_{I,J}=\sum_{\substack{(d,w)\in\mathcal T\\d=q+c}} w .
    $$

## Source or original work

    Jiang Zeng, Continuous Narayana Interpolations: Hankel Total Positivity and Log-Convexity Preservation, arXiv:2610.19548v3 (20 October 2026), doi:10.48550/arXiv.2610.19548. §9, printed p. 21, paragraph beginning “The classical Gegenbauer approach”, sentence “A natural open problem is an explicit coefficientwise-positive formula for their interior coefficients.” The normalization is in Theorem 4.1, equations (4.1)–(4.2), printed p. 9.

## Definitions and assumptions

    The parameter $\theta$ is any nonnegative real number, the tail offset $r$ is any nonnegative integer, and the order $k$ is any positive integer. The tuples $I=(i_0<\cdots<i_{k-1})$ and $J=(j_0<\cdots<j_{k-1})$ consist of nonnegative integers and are chosen independently. All polynomials belong to $\mathbb R[X]$. Write
    $$
    \rho_\theta(h)=
    \begin{cases}
    2/(1+\theta), & h=1,\\
    h(h+2\theta-1)/((h+\theta-1)(h+\theta)), & h\ge2,
    \end{cases}
    \qquad b_h=\rho_\theta(r+h)\quad(h\ge1).
    $$
    The matrix $L_d$ uses vertices $0,\ldots,d-1$, diagonal $1+X$, upper diagonal $1$, and lower entry $Xb_h$ at $(h,h-1)$ for $h\ge1$. All other entries are zero. This gives the moments of the tail obtained by deleting the first $r$ Jacobi vertices. At $r=0$, these are the original row polynomials (1.1)–(1.2).
    
    The reference edge weight $a_h$ is $\rho_\theta(h)$ for $0\le\theta<1$ and $1$ for $\theta\ge1$. For $0\le v\le n$, set
    $$
    e(n,v)=
    \begin{cases}
    1, & \theta=0\text{ and }v\in\{0,n\},\\
    0, & \theta=0\text{ and }0<v<n,\\
    \displaystyle\binom{n}{v}\frac{(\theta)_v(\theta)_{n-v}}{(\theta)_n}, & 0<\theta<1,\\
    1, & \theta\ge1 .
    \end{cases}
    $$
    Here $(\theta)_n$ is the rising factorial and $(\theta)_0=1$. An empty product has value one, and a sum over no choices has value zero. A chain with no transitions contributes one when its endpoints agree.

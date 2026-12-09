# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Pronko’s second central coefficient conjecture for the periodic Fredkin chain

## Original statement

    Let $N\ge 5$. In Pronko’s ordered and normalized Chevalley data for the $N$-site periodic Fredkin chain, suppose the central decomposition
    $$
    p=S^z-\sum_{i=1}^{\lceil N/2\rceil}\alpha_i h_i
    $$
    of (4.3) is given. Must $\alpha_2=N-1$ hold for every such $N$ and decomposition?

## Source or original work

    Andrei G. Pronko, Symmetries of the periodic Fredkin chain, arXiv:2507.18291v2 (30 September 2025). §4.3, printed p. 11, paragraph beginning “Inspecting values of αₖ’s in Table 2”, second explicit coefficient claim, “α₂ = N − 1 for N ⩾ 5”. The ordering and normalization are in §4.2 and the decomposition is (4.3). Journal DOI 10.1088/1751-8121/ae1644.

## Definitions and assumptions

    Work over $\mathbb C$ on the full spin space $(\mathbb C^2)^{\otimes N}$. Use $S^z=\tfrac12\sum_j\sigma_j^z$ and $\Sigma^\pm$ from (3.1), the sum of products of local operators with net spin change $\pm1$. Let $n=\lceil N/2\rceil$ and start the recursive sequence with $(X_0,Y_0)=(\Sigma^+,\Sigma^-)$. Set
    $$
    D_k=[X_k,Y_k],\qquad (X_{k+1},Y_{k+1})=([D_k,X_k],-[D_k,Y_k]).
    $$
    As in (4.2), $e_i=\sum_{k=0}^{n-1}c_{ik}X_k$ and $f_i=\sum_{k=0}^{n-1}c_{ik}Y_k$ use common complex coefficients for the two signs. The positive generators are nonzero, $[e_i,f_j]=\delta_{ij}h_i$, and $[h_i,e_j]=A_{ij}e_j$. The Cartan matrix has diagonal entries $2$, adjacent entries $-1$ and zero entries elsewhere, with the final-edge exception $A_{n-1,n}=-2$ for odd $N$ and $A_{n,n-1}=-2$ for even $N$. Centrality means $[p,\Sigma^+]=[p,\Sigma^-]=0$.

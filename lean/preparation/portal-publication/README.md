# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Meddaugh–Stephens Question 5.5 on a Language Criterion for Neighborhood 2-Shadowing

## Original statement

    Let \(X\) be a two-sided subshift over a finite alphabet, with shift \(\sigma\) and a metric \(d\) compatible with the product topology on \(X\). Write \(\mathcal B(X)\) for the finite words occurring in points of \(X\).
    
    Neighborhood 2-shadowing means that for every \(\varepsilon>0\) there is \(\delta>0\) such that every sequence \((x_i)_{i\ge0}\) in \(X\) with \(d(\sigma x_i,x_{i+1})<\delta\) for all \(i\ge0\) has a fixed nonempty set \(S\subseteq X\) with \(|S|\le2\) and \(\operatorname{diam}(S)<\varepsilon\). For every \(i\ge0\), some \(s\in S\) must satisfy \(d(\sigma^i s,x_i)<\varepsilon\).
    
    Is neighborhood 2-shadowing equivalent to the following language condition for every such \(X\)? For each \(k\ge0\) there is one \(m\ge k\) such that, for every \(n\ge0\) and every word \(w\) on \([-m,n+m]\) with \(w|_{[i-m,i+m]}\in\mathcal B(X)\) at each time \(i=0,\ldots,n\), the times \(1,\ldots,n\) can be colored with two colors. For each color there must be a word \(u\in\mathcal B(X)\) indexed by \([-k,n+k]\) that agrees with \(w\) on \([-k,k]\) and on \([i-k,i+k]\) at every time of that color. The agreement at time zero applies to both words, even if a color is unused.
    
    For a forward subshift \(X\subseteq\mathcal A^{\mathbb N}\), ask the same equivalence with the word intervals \([0,n+m]\) and \([0,n+k]\), the windows \([i,i+m]\) and \([i,i+k]\), and the initial window \([0,k]\).

## Source or original work

    Meddaugh and Stephens, arXiv:2509.04312v1, Question 5.5. Definition 2.1 specifies the tracing property, and Section 2 introduces the language and the forward-shift convention.

## Definitions and assumptions

    A closed subshift of a finite discrete alphabet with integer or natural-number coordinates and a metric compatible with its product topology. Pseudo-orbits are indexed by the nonnegative integers in both settings.

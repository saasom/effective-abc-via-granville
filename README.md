# Effective abc via Granville’s inequality for binary forms

**Sigurd Høystad**

The single theorem in [ABCSolution.lean](ABCSolution.lean) deduces effective abc from the [Granville, Ridout and Roth inequalities](https://github.com/saasom/effective-granville-ridout-roth). The key observation is $F(c,a)=ca(c-a)=abc$ for $F(X,Y)=XY(X-Y)$. A radical bound for the whole value of this cubic therefore counts exactly the primes needed for abc.

OpenAI proved effective abc in Lean first. Its [specialized proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Effective/Main.lean#L55-L60) gives a smaller multiplier. Here the same binary-form estimate that yields the reduced Ridout and Roth inequalities also gives the classical abc exponent. This is a source-based adaptation.

## The inequality

Fix any real $\delta>0$. For all positive integers $a,b$ with $\gcd(a,b)=1$ and $a+b=c$, [EffectiveABCViaGranville.effective_abc](ABCSolution.lean#L101-L110) proves

$$
c\le K(\delta)\operatorname{rad}(abc)^{1+\delta},
\qquad
K(\delta)=\exp\!\big((1+\delta)\,3(1+\log 2)\,R(m)\big),
\qquad
m=\left\lceil\frac{1+\delta}{\delta}\right\rceil .
$$

The radical is the product of the distinct prime divisors. There is no ordering condition on the summands and no lower bound on the height. Logarithms are natural. The function $R$ is the degree-three specialization of the Granville height multiplier, written out as `abcCutoff` in [ABCChallenge.lean](ABCChallenge.lean). Put $E=10^4m$, $s=2^{10^{10}\cdot 3E}$, $L=2^{2^{s^2}}$ and $S=L^{200}$. Then

$$
k=2^{\lceil 2\exp(\exp(\exp S))\rceil},\qquad
Q=k^2,\qquad n=Q^2\lceil\exp k\rceil,\qquad
R(m)=\exp(\exp n).
$$

This explicit real expression is noncomputable in Lean. We give no practical evaluator or algorithm for the optimal multiplier.

## Why the cubic suffices

[ABCSolution](ABCSolution.lean) imports `EffectiveGranville.Charts` and `EffectiveGranville.Main` directly from the [pinned Lake dependency](https://github.com/saasom/effective-granville-ridout-roth/tree/c9639a711c8d4546fa6b61c793086f47a74edbe7). It uses `Descent.granville_additive Descent.strong`, the proof of [effective_granville_additive](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Solution.lean#L23-L31).

1. The affine polynomial $f=X^2-X$ is monic, hence primitive, and its two distinct roots give separability over the rationals. Homogenizing to degree three adds the simple factor $Y$. The sum of the absolute coefficients is two, so the coefficient height is $1+\log 2$.
2. At $(c,a)$ the coordinates are coprime because $\gcd(a+b,a)=\gcd(b,a)=1$. The value $abc$ is positive and the logarithmic height is $\log c$. With $\varepsilon=\delta/(1+\delta)$ we have $0<\varepsilon<1$ and $\lceil1/\varepsilon\rceil=m$. The [specialization](ABCSolution.lean#L74-L89) gives

$$
(1-\varepsilon)\log c
< \log\operatorname{rad}(abc)+3(1+\log 2)R(m).
$$

3. Since $1-\varepsilon=1/(1+\delta)$, multiplying by $1+\delta$ and exponentiating gives the stated weak inequality. The [last step](ABCSolution.lean#L91-L110) uses positivity of $c$ and of the product of primes.

## Sources and scope

The classical question of Masser and Oesterlé asks for a constant for each positive increment. See [Oesterlé, Conjecture 3](https://www.numdam.org/item/SB_1987-1988__30__165_0/) and [Granville, *ABC allows us to count squarefrees*](https://doi.org/10.1155/S1073792898000592) for the binary-form context.

OpenAI’s [*The abc conjecture* (11 December 2026), Theorem A](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L128-L137) gives a six-level threshold in a maximum and treats the least multiplier for rational increments. Its [digit construction](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex#L1504-L1515) factors each entry separately. Here the imported [factorization](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/EffectiveGranville/Factorization.lean) groups primes by their multiplicity in one value. The specialization never needs to assign a prime to a particular summand or to the sum.

The [OpenAI Lean statements](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean) use a different four-level cutoff $3^{2^{q^3}}$, where $\eta=\delta/(1+2\delta)$, $w=2^{\lceil64000/\eta\rceil}$ and $q=2^{w^{50}}$. To see the size difference, $1/\eta\le m+1\le 2m$ gives $3w^{50}<s^2$, hence $2^{q^3}<L$. Since $R(m)>L$ and $3(1+\log 2)>\log 3$, their cutoff is smaller than $K(\delta)$. This comparison is informal.

The proof shares OpenAI’s Witt-vector methods and the one-target obstruction from [*Vojta’s conjecture and strong Bombieri–Lang* (11 December 2026)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/build/main.tex#L1345-L1367) through the Granville dependency. It does not invoke OpenAI’s final abc inequality. [formalization.yaml](formalization.yaml) records provenance and automated assistance. We have made no comprehensive priority search.

## Verification

Use Lean 4.35.0 and the committed Lake manifest. From the repository root run

```sh
lake exe cache get
lake --wfail build
lake --wfail build ABCChallenge ABCCompare
```

The default build checks the solution and [ABCAudit](ABCAudit.lean), including the exact axiom set `propext`, `Classical.choice` and `Quot.sound`. The isolated challenge has a single intentional placeholder. [ABCCompare](ABCCompare.lean) reads the compiled challenge as data and checks kernel definitional equality of the theorem types and both definitions. Neither the solution nor its audit imports the challenge. The [manual preflight workflow](.github/workflows/palomar-preflight.yml) uses [comparator.json](comparator.json).

Under Sigurd Høystad’s direction, Gemini Neon and GPT-6.3 Astra contributed through ChatGPT and OpenAI Codex. This repository is licensed under [Apache-2.0](LICENSE).

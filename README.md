# The exact list-decoding radius of the Spencer–Winkler strategy for binary feedback codes

Hoonseok Yoon · [ORCID](https://orcid.org/0009-0002-1850-4576)

[Preprint v1.0](https://doi.org/10.5281/zenodo.25694398) · [Paper and sources](https://github.com/hoonseokyoon/math/tree/main/preprints/spencer-winkler-radius) · [Statements](Challenge.lean) · [Proofs](Solution.lean) · [Proof map](PROOF-MAP.md) · [Scope and provenance](formalization.yaml)

An adversary can flip at most 46% of a binary transmission. After each bit the sender learns exactly what the receiver saw. The receiver can return three candidates. Is positive rate possible?

With unrestricted feedback encoding, yes. If the sender always follows the Spencer–Winkler rule, no. The two thresholds are $7/15$ and $343/751$. The first comes from the [unrestricted feedback theorem of singletaps](https://doi.org/10.5281/zenodo.25222518). This repository proves the second and gives an exact algorithm for every fixed list size.

## What the sender does

At a received prefix, count for each message how many flips it would take to produce that prefix. Order **all** messages by these counts, including those above the budget. Give opposite bits to consecutive ranks. The ordering of ties and the choice of first bit may change at each prefix. A strategy succeeds if at most $L$ messages remain within the budget for every received word.

At length $n$ and error fraction $\varepsilon$ the budget is $\lfloor \varepsilon n\rfloor$. A positive rate requires eventual success at all sufficiently large lengths with strictly positive lower limit of $\log_2(K_n)/n$. In every threshold below, equality is outside the positive-rate region.

## How the answer is obtained

Replace consecutive identical responses by runs of real duration. A run transfers score between adjacent ranks, up to half their gap. Let $v$ be the optimal score per unit time at rank $L+1$. The threshold is $(1-v)/2$. To prove optimality, the algorithm constructs both a path reaching the claimed speed and rational rows that bound every legal path.

| List size $L$ | Optimal speed | Threshold | Runs and rows in the certificate |
|---:|---:|---:|---:|
| 1 | $1/3$ | $1/3$ | 2 |
| 2 | $1/7$ | $3/7$ | 3 |
| 3 | $65/751$ | $343/751$ | 10 |
| 4 | $15751/255705$ | $119977/255705$ | 19 |

The list-three optimizing path is unique up to rescaling among alternating runs of positive durations. At list size two infinitely many optimizing shapes remain after fixing the total duration. For general $L$ one deterministic one-tape Turing machine prints the exact speed and a certificate in time polynomial in the **numerical value of $L$**, provided in unary.

The explicit comparison value $b_L=(2^L-1)/(2^{L+1}-1)$ agrees with the strategy's threshold exactly for $L=1,2$. For $L\geq 3$ the loss is strictly positive and has order $1/L$ as $L$ grows. The identification of $b_L$ with the unrestricted threshold belongs to prior work. The formal comparison uses the formula itself.

Finite tests detect a difference even at list sizes one and two. At list sizes one, two and three the first differences arise at lengths seven, five and four respectively. For fixed integers $L,E\geq 1$, the ratio of maximal message counts under alternation and unrestricted encoding tends to $(L-1+2^{-E})/L$. Both finite and fixed-error comparisons use the actual feedback game.

## Check the result

The project pins Lean 4.35.0-rc2 and [Mathlib 06535612](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). With Lean and Lake available through elan, run these commands from the repository root. Comparator's default sandbox requires Linux, bubblewrap, and working unprivileged user namespaces.

~~~sh
lake exe cache get
lake build Challenge Solution
lake --no-build --rehash build Challenge Solution
lake env leanchecker --fresh Solution
lake comparator
~~~

[Challenge.lean](Challenge.lean) imports only Mathlib. Each advertised theorem has one intentional proof hole in that statement-only file. [Solution.lean](Solution.lean) imports the completed development, which has **no dependency on Challenge**. [Comparator](comparator.json) checks six individual results and their conjunction, `SpencerWinkler.main`. Their permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

The [manual workflow](.github/workflows/palomar-preflight.yml) calls the full Palomar mechanical preflight on a public checkout of the selected commit. It is intended for a responsible author or maintainer. Running it does not register a result. The repository makes no claim of external peer review.

## Provenance

The manuscript and this companion use the same mathematical specification. The [proof map](PROOF-MAP.md) explains the module port and prior results. The author directed the research and takes responsibility for its claims. The author used OpenAI GPT-6.3 Astra Max through Codex for mathematical exploration, Lean development, manuscript preparation and internal review. The [metadata](formalization.yaml) records the respective roles.

The submitted Lean code is licensed under [Apache 2.0](LICENSE). See [NOTICE](NOTICE) for attribution.

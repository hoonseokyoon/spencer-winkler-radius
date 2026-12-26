# From the mathematical claims to Lean

The specification of record lives in [Challenge.lean](Challenge.lean). Its seven theorems have the exact types proved by the wrappers in [Solution.lean](Solution.lean). All seven definitions of the claimed propositions can also be read in [Statement.lean](SpencerWinkler/Statement.lean). Each target below has namespace `SpencerWinkler`. The implementation uses `P004.Paper`.

| Manuscript | Compared declaration | Proposition | Proof |
|---|---|---|---|
| Theorem A, fluid reduction | `reduction` | `A` | [theoremA](SpencerWinkler/Asymptotics.lean) |
| Theorem B, exact computation | `synthesis` | `B` | [theoremB](SpencerWinkler/MainProof.lean) |
| Fixed numbers of messages | `fixedMessages` | `FixedMessages` | [fixed_messages](SpencerWinkler/Fixed.lean) |
| Small lists | `smallLists` | `Cases` | [paper_cases](SpencerWinkler/Assembly.lean) |
| Theorem C, separation | `comparison` | `C` | [theoremC](SpencerWinkler/Assembly.lean) |
| Theorem D, fixed error budget | `fixedErrors` | `D` | [theoremD](SpencerWinkler/VolumeLimit.lean) |
| Conjunction | `main` | `Main` | [paper_main](SpencerWinkler/MainProof.lean) |

## The game and the rate threshold

[Survival](SpencerWinkler/Survival.lean) defines chronological feedback, the mismatch count of each message and the inclusive error budget. [RankGame](SpencerWinkler/RankGame.lean) relates every pure strategy to the same rank calculus, including arbitrary choices at ties. The manuscript uses one-based ranks. Lean starts at zero, so the first disallowed rank has index $L$.

[Quantile](SpencerWinkler/Quantile.lean) recovers ordered partial sums from the cumulative counts of messages at each error budget. [Transfer](SpencerWinkler/Transfer.lean) controls the difference between the finite and real updates. [RunMetric](SpencerWinkler/RunMetric.lean) rounds cumulative run lengths. [Fixed](SpencerWinkler/Fixed.lean) obtains finite bounds from any attaining path, with $j=L+1$, $h$ runs and $K\geq j+h$. For sufficiently large fixed $K$ the threshold itself is impossible at every length.

[Pressure](SpencerWinkler/Pressure.lean) bounds the accumulated rounding errors. [Asymptotics](SpencerWinkler/Asymptotics.lean) proves the positive-rate threshold, a converse on arbitrary increasing subsequences, a constructive rate bound, and the sparse-message limit. This route does not require the optimizer in Theorem B.

## Exact computation

[SynthesisSpec](SpencerWinkler/SynthesisSpec.lean) describes what the rational search returns. [SynthesisEnergy](SpencerWinkler/SynthesisEnergy.lean) bounds the number of updates. [SynthesisDyadic](SpencerWinkler/SynthesisDyadic.lean), [DyadicSearch](SpencerWinkler/DyadicSearch.lean) and [ExactOutput](SpencerWinkler/ExactOutput.lean) separate candidate rational speeds and select the real optimum. For $H=72(64L)^2+2$, the certificate has at most $H$ runs and $H$ rows. Each row has length at most $L+1+H$ before zero extension.

The bit cost is part of the theorem. [WordPoly](SpencerWinkler/WordPoly.lean), [BitNat](SpencerWinkler/BitNat.lean), [PolyRat](SpencerWinkler/PolyRat.lean) and [Serialize](SpencerWinkler/Serialize.lean) account for bit operations and exact rational output. [Uniform](SpencerWinkler/Uniform.lean) proves the uniform word computation. [MachineBuilder](SpencerWinkler/MachineBuilder.lean), [MachineOutput](SpencerWinkler/MachineOutput.lean) and [MachinePoly](SpencerWinkler/MachinePoly.lean) implement the move to one tape. The machine reads $L$ ones and stops with the self-delimiting bits of the certificate followed by a blank. Its polynomial is independent of $L$.

## Concrete cases, separation and volume

[FluidCheck](SpencerWinkler/FluidCheck.lean) and [FluidValues](SpencerWinkler/FluidValues.lean) lift finite inequalities to all real runs. [FluidUnique](SpencerWinkler/FluidUnique.lean) and [FluidCases](SpencerWinkler/FluidCases.lean) classify optimizers for the first three list sizes as specified in `Cases`. There is no assertion of minimal certificate length or uniqueness for list size four.

[HeatComparison](SpencerWinkler/HeatComparison.lean) compares the threshold with the closed expression $b_L$. [RankFinite](SpencerWinkler/RankFinite.lean) proves agreement of feasibility at **every** shorter length and **every** error budget. The first strict gaps all have a witness at one error.

| List size | First length | Unrestricted maximum | Alternating maximum |
|---:|---:|---:|---:|
| 1 | 7 | 16 | 12 |
| 2 | 5 | 10 | 8 |
| 3 | 4 | 9 | 8 |

At list size three, length at least one and at least nine messages, the minimum of $7n-15E$ is 13 for unrestricted encoding and 14 for alternation. [ThreeOptimality](SpencerWinkler/ThreeOptimality.lean), [Consequences](SpencerWinkler/Consequences.lean) and [RankMargin](SpencerWinkler/RankMargin.lean) supply the bounds and the attaining examples.

[VolumeFinite](SpencerWinkler/VolumeFinite.lean) and [VolumeLimit](SpencerWinkler/VolumeLimit.lean) take a positive integer error budget fixed independently of length. For each strategy class multiply the maximum number of messages by the Hamming ball volume and divide by $2^n$. The limits are $L-1+2^{-E}$ and $L$ for alternating and unrestricted encoding, respectively.

## Source and scope

The original proof uses Lean 4.34.1 and Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. The SHA-256 of its statement source is `58e5eec0bd5ad6aa3ed3ba6b435f7d3773e24d55b920cdbfc832fb224a3a3878`. The imported encoder game has source digest `ce65d4bac62097e4e9e77ea1cf923343f54ed80df4ee9fd7d45f64999deb77ee`.

The port adds headers, namespace-qualified module imports and exported visibility to 80 modules, and removes diagnostic print commands. The mathematical proof bodies are unchanged. The standalone Challenge copies the five required game definitions and the whole specification, with comments adapted for readers. The two developments have distinct compiler and Mathlib revisions.

[Spencer and Winkler](https://doi.org/10.1017/S0963548300000080) and [Gupta and Zhang](https://doi.org/10.4230/LIPIcs.ITCS.2025.60) provide the starting points for the ranking strategy and the first two thresholds. Gupta and Zhang also give the list-three upper bound $31/67$. The exact unrestricted benchmark is attributed to [singletaps](https://doi.org/10.5281/zenodo.25222518). The proposition `FreeLaw` records this context. None of the compared statements assumes it. These proofs import no external feedback-code formalization.

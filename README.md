# Extending finite Sidon prefixes beyond the separation bound

**Javi Lopez · 23 December 2026**
[Paper](paper.pdf) · [Source](paper.tex) · [Lean 4](formal/Extension.lean) · [Checks](checks/singer.py) · [Actions](https://github.com/Javilop/erdos-44-sidon-prefixes/actions)

Fix a Sidon set $A$ in $[1,N]$. Write $E(M)$ for the largest size of a Sidon set in $[1,M]$ whose intersection with $[1,N]$ is exactly $A$. Here Sidon means that all unordered pair sums, including doubles, are distinct.

For every fixed prefix of size $k$, the lower limit of $E(M)/\sqrt M$ **strictly exceeds** the separated-block coefficient $1/\sqrt 2$. For $k\ge4$ put $r=k-3$. For every $0<t<1$ we prove

$$
\liminf_{M\to\infty}\frac{E(M)}{\sqrt M}
\ge \frac{(1+t)/2+(1-t^{r+1})/(2(r+1))}{\sqrt{1+t}}.
$$

For every four-element prefix the bound improves to $25/24-5/(8e)>0.8117420159$. These are partial results on [Erdős #44](https://www.erdosproblems.com/44). They do not give coefficient one for arbitrary prefixes or a uniform gain independent of $k$.

## How to check the proof

| Result | Where to start | Evidence |
| --- | --- | --- |
| Strict improvement for every fixed prefix | §2, independent of §§3–5 | Average the translation of a perfect difference set. The cost is quadratic in the overlap, while the length saved is linear. |
| Bound with parameter $t$ | §§3–4 | Use Sawin’s three-mark embedding and the external partner map used by Davis. The joint distribution counts a deleted point only once even when several marks forbid it. |
| Four marks | §5 | The ordered sums form paths. A single deletion can remove two conflicts. A genus-one curve counts competing choices for the same parent. The path length cutoff is held fixed as the prime grows. |
| Finite extension | [Extension.lean](formal/Extension.lean) and [Audit.lean](formal/Audit.lean) | Lean proves the exact-prefix conclusion from a finite cover, the smaller-summand rule and the saving from disjoint links. |

The choice of links, the existence of the embedded Singer sets, character estimates, volume calculations and asymptotic statements are written arguments. The Python examples illustrate finite identities and verify the constructed sets.

## Reproduce

Use Python 3.10 or later for the finite checks. The PDF check requires Poppler and either Tectonic or pdfLaTeX with the packages listed in the [workflow](.github/workflows/check.yml).

```sh
sha256sum --check SHA256SUMS
python3 -B checks/singer.py
bash checks/build.sh
```

On macOS the first command can be replaced by `shasum -a 256 -c SHA256SUMS`. The script certifies perfect difference sets for 13 primes from 29 through 1009. It tests the simultaneous rule on the prefix $\{1,2,4,8,13\}$ and the linked deletion rule on $\{1,2,4,8\}$. The latter gives 1,086 conflicts, 268 disjoint pairs and 21 parents with two distinct children across the tests. Modular paths are compared with integer sums, including the exact multiplicities of diagonal pairs. The script checks the final sets by both sums and differences. The last arithmetic test evaluates the finite bound of §5.6 through depth 15 with exact fractions.

For Lean 4.36.0, use the toolchain and Mathlib revision in `formal/`. From the repository root with Lean and Lake available, run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The check requires 11 axiom reports, each contained in the standard set `propext`, `Classical.choice`, `Quot.sound`. It rejects 11 deliberately altered statements using the original proof terms and replays the formal package including imports with `leanchecker --fresh`. A rejection tests that statement's connection to its proof, without deciding whether some other argument could prove the altered statement.

Javi Lopez used OpenAI Codex extensively for research, proof development, formalization, verification, programming and writing. Prior results and their scope are cited in the [article](paper.pdf).

Code is under [MIT](LICENSE). The manuscript, explanatory notes and applicable data are under [CC BY 4.0](LICENSE-DATA).

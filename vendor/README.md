# Copies of two dependencies

This directory holds copies of two Lean packages that the proof uses. Both are by Google DeepMind,
under Apache 2.0, and each copy keeps its license file, copied unchanged. On the branch `master`,
the project requires the same code from GitHub instead. This branch, `palomar`, uses the copies so
that the [Palomar](https://github.com/PalomarRegistry/PalomarSubmission) registry can build the
project. The reasons are below.

## `PaperLib`: five modules of formal-papers

The five Lean files in [`PaperLib`](PaperLib) are copied, unchanged, from the library PaperLib of
[google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers), at commit
[`73c76b4`](https://github.com/google-deepmind/formal-papers/tree/73c76b4ba5589d4214cc55baeacc7d3984d29c86).
They are the ellipsoid method for linear programs (`lpMinimize`, `computableInPolyTime_lpMinimize`),
which solves the Held–Karp relaxation in step 1 of Algorithm 1.

The proof uses these five modules of PaperLib and no other. The whole of formal-papers has
85,809 Lean files, and its lakefile requires the library TauCeti, which these five modules do not
import. Palomar builds the dependencies it trusts, such as TauCeti, before it builds the project.
It builds every TauCeti module that a source file of the other dependencies imports. With the
whole of formal-papers, the source files of the dependencies import 16,399 TauCeti modules.
Palomar narrows the build only to at most 4,096 modules, so it builds all 33,922 modules of
TauCeti, and that build ran out of memory on its machine. With this copy, TauCeti is no longer a
dependency, and nothing of it is built.

[`PaperLib/lakefile.toml`](PaperLib/lakefile.toml) has the options and the requirements of the
upstream lakefile, without TauCeti, and declares only the library `PaperLib`. The package is named
`PaperLib`, the name under which the package below requires it, so that package uses this copy
too. The checksums of the copied files:

| File | SHA-256 |
| --- | --- |
| `PaperLib/Optimization/LinearProgramming/EllipsoidComplexity.lean` | `99d948f12cbc5b06d1e8c147b7fdb2cb75a751867db4d31273d8714dcd2799fe` |
| `PaperLib/Optimization/LinearProgramming/EllipsoidLP.lean` | `f52ea60320a0b3f8a0076541f0ce6d0a747ce98cf0c88234a47d0e3a497f3528` |
| `PaperLib/Optimization/LinearProgramming/EllipsoidPolyTime.lean` | `55a63f272602881edeff6060aac155c4c0be51c865cb52eccc1540f9b5e53261` |
| `PaperLib/Optimization/LinearProgramming/RationalEllipsoid.lean` | `bad12f182b506f3f30db4a4b34e756a941dc627e33f47d2abc3793c78f235b46` |
| `PaperLib/Optimization/LinearProgramming/RationalEllipsoidRun.lean` | `e5e8cb56e1b2d6b48b55225955f76f3057b19e15e874aba30d5dc30d573b6651` |

## `arxiv-2002-10627`: the blossom algorithm of formal-papers-2020

The directory [`arxiv-2002-10627`](arxiv-2002-10627) is the directory `arxiv/2002.10627` of
[google-deepmind/formal-papers-2020](https://github.com/google-deepmind/formal-papers-2020) at
commit
[`85224ec`](https://github.com/google-deepmind/formal-papers-2020/tree/85224ec4eabfb66abfce50d46517a452a2ebff06/arxiv/2002.10627),
copied whole and unchanged, including its lakefile. It is the formalization of arXiv 2002.10627,
whose blossom algorithm for minimum cost perfect matching (`edmondsFinalState`) finds the
matching of Algorithm 1.

On `master`, the project requires this package from GitHub, as the subdirectory `arxiv/2002.10627`
of the repository. Palomar lets a build write only to the directory `.lake` at the top of each
package's repository, and Lake writes the build of a package in a subdirectory to the `.lake` of
that subdirectory. So the build of this package failed there with "read-only file system". As a
copy in this repository, it is an ordinary package whose `.lake` Palomar lets the build write.

Git can check that the copy is unchanged: in a clone of this repository and one of
formal-papers-2020, `git rev-parse HEAD:vendor/arxiv-2002-10627` and
`git rev-parse 85224ec:arxiv/2002.10627` both print `4c8f27e3ec02cf5b272463882d650245ca773ef1`.

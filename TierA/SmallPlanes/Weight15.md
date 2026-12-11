# Replaying the published weight-15 certificates

Bright, Cheung, Stevens, Roy, Kotsireas and Ganesh reduce the weight-15 case of the order-ten projective plane problem to a search for a partial incidence matrix with 51 rows and 75 columns. The smaller archive adds 41,475 clauses that discard completions equivalent to retained representatives. The larger archive uses the base formula with the same initial matrix and no additional blocking clauses. Sections 2 and 3 give the mathematical reduction and SAT encoding. Sections 4.1 and 4.2 describe the two certificates. [Paper](https://arxiv.org/pdf/1911.04032) · [University of Waterloo certificate archive](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs)

| Input | SHA-256 |
| --- | --- |
| `weight_15_drat_0.zip` | `c58380e86f6216269331ad89b032db417d6e1ad4c9f50b1dda530bcc5cbe4a81` |
| `w15-51.blocking.cnf` | `16595c0f94c486495721e703805c2a4fda2b0c3a5f257976f510912185dfe883` |
| `w15-51.proof` | `a290b4e2773f3bf3e8cedf5e545834dad347c2d0c2e60f7b7e7750526926de35` |
| `weight_15_drat_full.7z` | `6c9cc67cb8e76e3d5ed46055821e78f1e487df77589e759e927bd292306c87e3` |
| `w15-51.cnf` | `318ae12a5a1b9db48f4ec72fd11441d9d37bb531f1ab3eb837daf396dbd75289` |
| `w15-51.full.proof` | `2e08847afcf32f0835d797dbdca3d6fa57a147b7a84a378a9797be34e0e26f8c` |

Run the following in a fresh directory with Git, a C compiler, Make, curl, unzip and bsdtar. The checksum command uses GNU coreutils. On macOS use `shasum -a 256`.

```sh
curl -fL https://uwaterloo.ca/mathcheck/sites/default/files/uploads/documents/weight_15_drat_0.zip -o weight_15_drat_0.zip
curl -fL https://bitbucket.org/cbright/projective-plane-proofs/raw/a3f56ace2f67431dc97cab6f7415b7708c5093f1/weight_15_drat_full.7z -o weight_15_drat_full.7z
unzip -q weight_15_drat_0.zip
bsdtar xf weight_15_drat_full.7z
sha256sum weight_15_drat_0.zip w15-51.blocking.cnf w15-51.proof weight_15_drat_full.7z w15-51.cnf w15-51.full.proof
git clone https://github.com/marijnheule/drat-trim.git
git -C drat-trim checkout --detach 2e3b2dc0ecf938addbd779d42877b6ed69d9a985
make -C drat-trim drat-trim lrat-check
./drat-trim/drat-trim w15-51.blocking.cnf w15-51.proof -L weight15.lrat
./drat-trim/lrat-check w15-51.blocking.cnf weight15.lrat
./drat-trim/drat-trim w15-51.cnf w15-51.full.proof
```

The first formula has 120,729 clauses. DRAT-trim reported `s VERIFIED` and the LRAT checker separately reported `c VERIFIED` on the converted proof. The LRAT file from this run had SHA-256 `9efb4d09fcc034046fa41878a056efaffaa64df9e7a312de7db1d577bcc98517`. [Checker source at the verified revision](https://github.com/marijnheule/drat-trim/tree/2e3b2dc0ecf938addbd779d42877b6ed69d9a985)

On the base formula without the 41,475 additional symmetry clauses, DRAT-trim also reported `s VERIFIED`. It checked a proof core containing 18,293 of the 79,254 input clauses and 4,842,000 lemmas, using 222,691,001 resolution steps in 403.130 seconds.

We regenerated the base formula from the authors’ `initial_matrix` using `projplane_sat.py 51 75`, converting its two Python 2 print statements to Python 3 syntax. Sorting the literals within each clause and comparing clause multisets reproduced all 79,254 archived clauses, including duplicates. The formula has 79,248 distinct clauses. [Authors’ generator, initial matrix and driver](https://bitbucket.org/cbright/mathcheck2/src/62db4780684028102da50b1fedab2501d3d47fb2/lams_problem/weight15/)

## Compiled Lean replay

From the certificate directory used above, set `replay` to the path of [check_weight15.py](replay/check_weight15.py) in this checkout. With Python 3, curl, Lean 4.33.1 and Lake available, run these commands. The script verifies the archived formula’s hash, builds the pinned LRAT-Catcher code in a temporary directory, and calls its resumable checker with blocks of 8,192 proof actions. The driver translates DRAT-trim’s clause identifiers to the consecutive positions used by Lean. [Lean driver](replay/BinaryReplay.lean) · [Checker and soundness proofs](https://github.com/leansolving/lrat-catcher/blob/cbc980a934cfcfbd942462c7b6db2e88750e4874/LRATCatcher/Stream.lean)

```sh
./drat-trim/drat-trim w15-51.blocking.cnf w15-51.proof -C -L weight15-small.blrat
python3 "$replay" w15-51.blocking.cnf weight15-small.blrat
./drat-trim/drat-trim w15-51.cnf w15-51.full.proof -C -L weight15-full.blrat
python3 "$replay" w15-51.cnf weight15-full.blrat
```

The smaller binary LRAT had SHA-256 `8be48e08dfe79a6068feaac108dadbcae15b9055cc8b3005e436cfa5ef539e61`. The driver accepted all 589,919 actions and rejected a test certificate that asserted the empty clause without any supporting steps. An independent invocation of Lean’s standard library function `Std.Tactic.BVDecide.LRAT.check` also returned `true` on the smaller formula after normalizing the ASCII LRAT. [Standard library checker and `check_sound`](https://github.com/leanprover/lean4/blob/v4.33.1/src/Std/Tactic/BVDecide/LRAT/Checker.lean)

For the 79,254-clause formula without the additional blocking clauses, the driver accepted 7,202,767 actions. Its binary LRAT was 917,995,929 bytes with SHA-256 `c81808edf5b9a8e2a3e0367cc7d26a50b605596c444572e032328cd96f935008`. The packaged run, including compilation, took 97.30 seconds on macOS ARM64 and reached 983,302,144 bytes of resident memory.

These runs check the specified Boolean formulas. The Lean replay evaluates the certificate using the native compiler and runtime. Kernel-checking the result would also require a Lean proof that the checker accepts these concrete inputs. A Lean theorem about planes requires a formal derivation of the initial matrix and clauses from the geometric and coding hypotheses. The complete order-ten theorem also uses the weight-16 and primitive weight-19 cases. [Authors’ explanation of the verification scope](https://arxiv.org/pdf/1911.04032#page=3) · [Complete case list](https://uwaterloo.ca/mathcheck/download/projective-plane-proofs)

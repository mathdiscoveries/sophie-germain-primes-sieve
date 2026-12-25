# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/cert/data/sieve_a.c` | See the comment at its top; it also names files that are not here | Section 4 | not run for this page |
| `paper/cert/data/sieve_b.c` | See the comment at its top; it also names files that are not here | Section 4 | not run for this page |
| `paper/cert/tables.py` | Check the two sieve tables against each other and print the enclosure of the partial sum S(10^14) that both support. | Section 4 | used by `cert/tail.py` |
| `paper/cert/tail.py` | Upper bounds for the tail of the sum of reciprocals of Sophie Germain primes beyond x0 = 10^14, with directed rounding throughout. | Sections 3, 4 | 148 s |
| `paper/compute.py` | Hermetic verification and computation for sophie-germain-primes-sieve. | Sections 1, 6 | 22 s |
| `paper/figures/make_discovery_architecture.py` | Discovery and proof architecture for Draft 3, drawn at print scale (7.10 in x 3.95 in). | not named in the text | 2 s |
| `paper/figures/make_hero_graphic.py` | Page-1 hero banner, drawn at 1:1 print scale (6.10 in x 1.55 in, 300 DPI). | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for standalone `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `cert/tables.out`.
They need Python 3 and matplotlib.
The programs in C need a C compiler.

## What was run again, and what was not

On 25 December 2026, on a Linux machine:

- `cert/data/sieve_a.c` ran up to 10^12 and `cert/data/sieve_b.c` up to 10^10. All counts and sums equal the recorded ones.
- The larger recorded ranges, up to 10^14, were not run again. The count of 132,822,315,652 Sophie Germain primes up to 10^14 rests on the recorded runs of the two programs in `cert/data/`.
- `compute.py`, `cert/tables.py` and `cert/tail.py` ran in full from the recorded counts and gave the recorded numbers again.
- `cert/tables.out` also has two lines on two smaller runs that we compared with the tables. Their files are not here, so the program does not print those two lines. All other lines come out the same.

These files belong to the edition 2026-12-13-v6 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `cert/data/sieve_a.c`: only comments differ. SHA-256 of the original: `8fc8cb279688bf9b1f4539598a0145a3b907dac8cd16ee4b0d42a39f5197276a`; of this copy: `147cc7c6d9b6bc3c84682dd844a90e671155d27142a507d5027336155745aa52`.
- `cert/data/sieve_b.c`: only comments differ. SHA-256 of the original: `78d617d4dfe71f06ef04d41d22263074febd4cd6e10b0b578c385cb6e99f83a7`; of this copy: `f510d219da7addb3f04921639c1e9167bdc7cdc73beba2a9f8b4f35670ed8695`.
- `lean-snapshot/SophieGermainBrun/receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `c63ae43f77d7d3c54ee7454a11b3bd987699b2602dfdbca88da87d8fa163b04e`; of this copy: `a17125ef62fd46ed6a211b0011c1b9454d6e3ad96fb430e59851f2d48aa1cdc6`.
- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `6dc31abd0ec46f1e67a10886d489437379562ba989119c99e6db6efb888a5cbc`; of this copy: `15078f6e1aab98b54640fb250deb6b90c8cebea45051e1b2984f72427a9a6bed`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `5578a23615177f555320f150c94aa2c9e13c7e4a982bcbbb709a754b1b91abf1`; of this copy: `5ed4857b29129e76e61fdac0cadfffec920caf0bb12b533b98408cf656c1ee2f`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `7d8e741306203047f8008338e620882d27816c0aaf194c5ed28ee3ebd26e02de`; of this copy: `a17125ef62fd46ed6a211b0011c1b9454d6e3ad96fb430e59851f2d48aa1cdc6`.
- `trust-boundary.json`: internal keys are left out and files are named as they lie in this folder; the checksums inside it are those of the originals. SHA-256 of the original: `4df1af60ff9799d4f161e459d63b38a2602d38c503fe21d0e233a8f33df918b5`; of this copy: `70381baf249d1cfebc68c1747eac40aa5765ad81eb31e0ac8819c26f796317fd`.

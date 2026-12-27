# The reference text

This folder holds the paper that this release of the library formalizes,

> F. Martin-Maroto, A. Ricciardo, D. Méndez, G. G. de Polavieja,
> *Infinite Atomized Semilattices*, arXiv:2311.01389, version 4

in the two forms in which arXiv distributes it:

- `InfiniteSemilattices2026.pdf`, the paper to read, as arXiv serves it; its first page
  carries arXiv's stamp, `arXiv:2311.01389v4 [math.AC] 24 Dec 2026` (SHA-256
  `fb6f22201e760b196305260d8a741f938910d51de1b269a7ba2bf34cf66e214b`);
- `InfiniteSemilattices2026.tex`, its LaTeX source, byte for byte (SHA-256
  `85eb4ed98fb6b66a44bf1e1c7912f0061a0065e5d1b99267e1eb70a9de1bf5de`). In arXiv's source
  package this file is named `IAS_v5_lean.tex`.

The source is included so that every number and every `\label` quoted in the Lean sources
and in the documents can be looked up in the file they were taken from.

Version 4 is version 3 with an account of this formalization added: a sentence in the
abstract, a paragraph at the end of Section 1, Section 5, Appendix A and three references.
Sections 2, 3 and 4, the ones that are formalized, are the same in the two versions,
character for character, so every number and every label is the one of version 3.

The paper belongs to its authors, who distribute it under the Creative Commons
Attribution-NonCommercial-ShareAlike 4.0 International licence (CC BY-NC-SA 4.0,
<https://creativecommons.org/licenses/by-nc-sa/4.0/>), as stated on its arXiv page,
<https://arxiv.org/abs/2311.01389v4>. The two files are redistributed here under that
licence. They are not covered by the Apache License 2.0 of the rest of this package.

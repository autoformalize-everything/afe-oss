# The PNG standard, vendored

| | |
|---|---|
| Document | Portable Network Graphics (PNG) Specification (Third Edition), W3C Recommendation 24 June 2025 |
| Source | https://www.w3.org/TR/2025/REC-png-3-20250624/ (`png-3.html`, and the 20 SVGs it embeds under `figures/`) |
| `png-3.html` | the Recommendation as published, unmodified; sha256 `a3ac82bb9eb8664b93961a2a9ff6def3d70e3a9f63d92721143c1f391d04edec` |
| `png-3.md` | `python3 standard/convert.py` (pandoc 3.7.0.2); sha256 `536cf33077007e356fa95e97b61b45a616f9999f8680280afaefa4ce9966364f` |
| Errata | `errata.html`, from https://www.w3.org/2025/06/REC-PNG-20250624-errata (sha256 `e5348d0aa18909c62d021df5dd3f293ab0e5ffe3e8d20527619211e69c5a781c`): one entry, proposed, "corrections that do not affect conformance": the hexadecimal values in the `mDCV` example (§11.3.2.7) are wrong. `png-3.md` is not corrected for it. |
| License | [W3C Software and Document License](https://www.w3.org/copyright/software-license-2023/): Copyright © 1996-2025 World Wide Web Consortium. Both files keep the Recommendation's own status and copyright sections. |

This is the normative standard for the libpng formalization: what a PNG datastream is, which
chunks exist, how scanlines are filtered and interlaced, and what a decoder must and may do. It
is the edition libpng v1.6.59 (`../upstream`) follows: it reads the chunks this edition added
for HDR, `cICP`, `cLLI` and `mDCV` (since 1.6.45, `png.h:747-749`), but not its animation
chunks: `acTL`, `fcTL` and `fdAT` are left to the unknown-chunk handling
(`pngrutil.c:2971-2982`), so libpng decodes an APNG as its static image. Where libpng's
behaviour departs from the standard, the departure is a quirk (`Png.Spec.Quirks`,
`docs/DEVIATIONS.md`), never an edit here.

Read and cite `png-3.md`, by section number as its headings give it: `` `png-3.md §11.2.1` ``
(IHDR), `` `png-3.md §9.2` `` (the filter types), `` `png-3.md §D` `` (an annex).
`tools/check_citations.py` checks that every such section exists. `png-3.html` is there to
check the conversion against; do not edit any file here. To move to a later edition or apply
errata, replace `png-3.html` and `figures/` from the new Recommendation, rerun
`convert.py`, and update this table in the same commit.

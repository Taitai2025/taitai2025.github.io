# OpenCC character data used for search

This directory contains unmodified source files from [OpenCC ver.1.4.2](https://github.com/BYVoid/OpenCC/releases/tag/ver.1.4.2).

- Upstream repository: https://github.com/BYVoid/OpenCC
- Fixed commit: 025f371dc76b598d77384fbdab90c937471844d8
- Dictionary: data/dictionary/TSCharacters.txt
- Licence: Apache-2.0; the original LICENSE is included alongside the dictionary.
- Original TSCharacters.txt is 104,516 bytes, SHA-256 737c21c66f55a419dd6956cb3089476cdefc5a36877452631617696df1e5d925.
- Original LICENSE is 9,165 bytes, SHA-256 b534e465949558eec2597b04f5092b5e161236a68dfbfd04d547592ac3964308.
- The files' Git blob hashes were checked against the pinned upstream tree: fbe8912067fda73c3d3a491d5cc8bc3698125291 and 9f7a310eb2b143dfc4b73551ea60ca17eb2b981f respectively.
- The pinned upstream has no root NOTICE file. Upstream source notices are retained in TSCharacters.txt.

The site's generated derivative /scores/search-han.js is made by scripts/search_han.py.
The builder verifies both source checksums before generating the derivative. It takes only the first candidate of each official character entry, omits identity entries and resolves default-candidate chains to a terminal character. For this release that means 4,148 source rows, 3,222 changed keys, and one nontrivial chain, 薴 → 苧 → 苎. It does not infer other alternatives.

This is search folding, not a text-translation implementation. Both queries and search indexes use the same function after existing Unicode normalization. Displayed titles, source quotations, rights records, IDs, URLs, PDF filenames and download parameters are not modified. Different records are not merged or deduplicated by their folded titles. The library's existing format and voice-number parsing runs after folding.

All code and character data needed at runtime are served by this website. There is no CDN, third-party API, dynamic import or dictionary fetch. The source dictionary and licence do not need to be downloaded by the browser for searching. Generated pages use a versioned local helper loaded before their versioned search script. A missing helper on an old or partially cached page falls back to the original exact-script search.

Limitations: first-candidate character folding deliberately does not implement OpenCC phrase segmentation, context-dependent ambiguity handling or regional vocabulary synonyms. Some distinct words can share a search form, as with ordinary simplified text. It is not suitable for rewriting published text. Source checksum changes require an explicit review of the pinned version and the search regressions, rather than a silent update.


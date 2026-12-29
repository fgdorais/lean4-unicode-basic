# Lean 4 / Unicode Basic

Basic Unicode support for Lean 4.

Unicode properties that are currently supported by `UnicodeBasic` include:

* `Alphabetic`
* `ASCII_Hex_Digit`
* `Bidi_Class`
* `Bidi_Control`
* `Bidi_Mirrored`
* `Canonical_Combining_Class`
* `Case_Folding`
* `Case_Ignorable`
* `Cased`
* `Dash`
* `Decomposition_Mapping`
* `Decomposition_Type`
* `Default_Ignorable_Code_Point`
* `Deprecated`
* `Diacritic`
* `Extender`
* `General_Category`
* `Grapheme_Base`
* `Grapheme_Extend`
* `Hex_Digit`
* `Hyphen`
* `ID_Compat_Math_Continue`
* `ID_Compat_Math_Start`
* `ID_Continue`
* `ID_Start`
* `Ideographic`
* `IDS_Binary_Operator`
* `IDS_Trinary_Operator`
* `IDS_Unary_Operator`
* `Join_Control`
* `Logical_Order_Exception`
* `Lowercase`
* `Math`
* `Modifier_Combining_Mark`
* `Name`
* `Noncharacter_Code_Point`
* `Numeric_Type`
* `Numeric_Value`
* `Pattern_Syntax`
* `Pattern_White_Space`
* `Prepended_Concatenation_Mark`
* `Quotation_Mark`
* `Radical`
* `Regional_Indicator`
* `Script`
* `Script_Extensions`
* `Sentence_Terminal`
* `Simple_Case_Folding`
* `Simple_Lowercase_Mapping`
* `Simple_Titlecase_Mapping`
* `Simple_Uppercase_Mapping`
* `Soft_Dotted`
* `Terminal_Punctuation`
* `Unified_Ideograph`
* `Uppercase`
* `Variation_Selector`
* `White_Space`
* `XID_Continue`
* `XID_Start`

To keep the `UnicodeBasic` library lightweight, only commonly used properties can be supported. If you need a property not yet in the list above, please submit a feature request!

## The Lean4 / Unicode family

This library is one of a small family of Lean 4 Unicode libraries. Each one has a narrow job, so
you only depend on what you need.

| Library | What it is for |
| --- | --- |
| **UnicodeBasic** (this library) | The foundation. Fast lookups of commonly used character properties such as general category, case mappings, numeric values, scripts and names, from compact precompiled tables. Start here. |
| [UnicodeData](https://github.com/fgdorais/lean4-unicode-data) | Direct access to the Unicode Character Database files themselves, such as `UnicodeData.txt`, `PropList.txt`, `CaseFolding.txt` and `SpecialCasing.txt`. Heavier than UnicodeBasic, but complete, and handy for properties UnicodeBasic does not cover or for checking it against the source. |
| [UnicodeFormat](https://github.com/fgdorais/lean4-unicode-format) | Encoding and decoding: UTF-8, UTF-16 and UTF-32, the byte-level encoding schemes with byte order marks, strict and lossy decoding, and streaming iterators. |
| [UnicodeLemmas](https://github.com/fgdorais/lean4-unicode-lemmas) | Proofs about UnicodeBasic properties, such as the fact that every cased character is alphabetic. |
| [UnicodeExtra](https://github.com/fgdorais/lean4-unicode-extra) | Unicode algorithms on whole strings that are too large or too specialized for UnicodeBasic, built on top of it. |

## Installation

Add the following dependency to your project's `lakefile.toml`:

```toml
[[require]]
name = "UnicodeBasic"
git = "https://github.com/fgdorais/lean4-unicode-basic.git"
rev = "main" # or any specific revision
```

Or this dependency to your project's `lakefile.lean`:

```lean4
require UnicodeBasic from git
  "https://github.com/fgdorais/lean4-unicode-basic.git" @ "main"
```

Then add `import UnicodeBasic` at the top of any Lean file where you plan to use this library.

## Usage

The main entry point is the root file `UnicodeBasic`. This file contains a description of the main API as well as all primary library functions. The file `UnicodeBasic.Types` contains all the primary data types used in the library.

The remaining files are implementation details. Some of these may be of interest for developers. For example `UnicodeBasic.CharacterDatabase` defines a stream type for parsing files from the [Unicode Character Database](https://www.unicode.org/Public/UCD/latest/ucd/).

## Lookup tool

The `util` package has a command line tool that shows the properties of characters, which is handy for checking what the library returns:

```sh
cd util && lake exe lookup é U+1F600 A..Z
```

Arguments can be code points (`U+00E9`, `0xE9` or `233`), ranges (`U+0041..U+005A` or `A..Z`) or text. Use `--all` to show every property, `--short` for one line per character, `--json` for one JSON object per line, and `--name` to search character names, as in `lake exe lookup --name greek small alpha`. Run `lake exe lookup --help` for all options.

## Documentation

Current documentation can be found at [www.dorais.org/lean4-unicode-basic/doc](https://www.dorais.org/lean4-unicode-basic/doc/).
Documentation is also provided for each release since version 1.1.0.

Users can also generate documentation locally using `lake build UnicodeBasic:docs` in the `docs` directory.

-----

* The `Lean 4 / Unicode Basic` library is copyright © 2023-2026 François G. Dorais. The library is released under the [Apache 2.0 license](http://www.apache.org/licenses/LICENSE-2.0). See the file LICENSE for additional details.
* The Unicode Character Database files are copyright © 1991-2026 Unicode®, Inc. The data tables in the `data` directory are derived from these files. The files are distributed under the [Unicode® Copyright and Terms of Use](https://www.unicode.org/copyright.html). See the file LICENSE-UNICODE for additional details.

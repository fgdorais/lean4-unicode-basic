/-
Copyright © 2024-2025 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import UnicodeBasic
import UnicodeData
public meta import Lean.Elab.Term

open Unicode

/-! Kernel reduction of property lookups -/

example : GeneralCategory.isLetter 'é' = true := by decide +kernel
example : GeneralCategory.isMark '\u0301' = true := by decide +kernel
example : GeneralCategory.isNumber '٣' = true := by decide +kernel
example : GeneralCategory.isLetter '日' = true := by decide +kernel
example : GeneralCategory.isLetter '\u0378' = false := by decide +kernel
example : isAlphabetic 'ا' = true := by decide +kernel
example : isIDStart 'é' = true := by decide +kernel
example : isIDContinue '٣' = true := by decide +kernel
example : isXIDContinue '\u037A' = false := by decide +kernel
example : isPatternSyntax '+' = true := by decide +kernel
example : isIDCompatMathStart '∂' = true := by decide +kernel
example : isDiacritic '^' = true := by decide +kernel
example : isGraphemeBase 'a' = true := by decide +kernel
example : isUppercase 'Σ' = true := by decide +kernel
example : isLowercase 'ς' = true := by decide +kernel
example : getUpperChar 'é' = 'É' := by decide +kernel
example : getLowerChar 'Σ' = 'σ' := by decide +kernel
example : getTitleChar 'ǆ' = 'ǅ' := by decide +kernel
example : (getScript 'ا').code = 0x41726162 := by decide +kernel -- Arab
example : (getScript '日').code = 0x48616E69 := by decide +kernel -- Hani
example : getBidiClass 'א' = .rightToLeft := by decide +kernel
example : getBidiClass '٣' = .arabicNumber := by decide +kernel
example : isBidiMirrored '«' = true := by decide +kernel
example : getCanonicalCombiningClass '\u0301' = 230 := by decide +kernel
example : isDefaultIgnorableCodePoint '\u200B' = true := by decide +kernel
example : getCanonicalDecomposition 'ǻ' = "a\u030A\u0301" := by decide +kernel
example : getCanonicalDecomposition '각' = "\u1100\u1161\u11A8" := by decide +kernel
example : getCaseFoldingChar 'Σ' = 'σ' := by decide +kernel
example : unconsCaseFolding 'ß' = (0x73, [0x73]) := by decide +kernel
example : getDigit? '٣' = some 3 := by decide +kernel
example : isNumeric '½' = true := by decide +kernel
example : getDecimalRange? '٣' = some ('٠', '٩') := by decide +kernel

/-! Agreement of the kernel copy of the `prop` table with the C table -/

open Lean Elab Term in
/-- The body of a definition, so that compiled code can run a `noncomputable` definition -/
elab "body_of% " id:ident : term => do
  let some (.defnInfo d) := (← getEnv).find? id.getId
    | throwError "{id} is not a definition"
  return d.value

/-- Computable copy of `Internal.bidiClassTree` -/
def bidiClassTree : Internal.BTree Nat := body_of% Unicode.Internal.bidiClassTree

/-- Computable copy of `Internal.bidiMirroredTree` -/
def bidiMirroredTree : Internal.BTree Nat := body_of% Unicode.Internal.bidiMirroredTree

/-- Computable copy of `Internal.combiningClassTree` -/
def combiningClassTree : Internal.BTree Nat := body_of% Unicode.Internal.combiningClassTree

/-- Computable copy of `Internal.defaultIgnorableTree` -/
def defaultIgnorableTree : Internal.BTree Nat := body_of% Unicode.Internal.defaultIgnorableTree

/-- Computable copy of `Internal.numericTree` -/
def numericTree : Internal.BTree Nat := body_of% Unicode.Internal.numericTree

/-- Computable copy of `Internal.caseFoldingTree` -/
def caseFoldingTree : Internal.BTree Nat := body_of% Unicode.Internal.caseFoldingTree

/-- Computable copy of `Internal.decompositionTree` -/
def decompositionTree : Internal.BTree Nat := body_of% Unicode.Internal.decompositionTree

/-- Computable copy of `Internal.caseTree` -/
def caseTree : Internal.BTree Nat := body_of% Unicode.Internal.caseTree

/-- Computable copy of `Internal.propTree` -/
def propTree : Internal.BTree Nat := body_of% Unicode.Internal.propTree

/-- Computable copy of `Internal.scriptTree` -/
def scriptTree : Internal.BTree Nat := body_of% Unicode.Internal.scriptTree

/-- Code points where the B-tree copies of the C tables and the C tables disagree -/
def treeTests : Array (String × (UInt32 → Bool)) := #[
  ("BidiClassTree", fun c =>
    CLib.lookupBidiClassIn bidiClassTree c.toNat == CLib.lookupBidiClass c),
  ("BidiMirroredTree", fun c =>
    CLib.lookupBidiMirroredIn bidiMirroredTree c.toNat == CLib.lookupBidiMirrored c),
  ("CombiningClassTree", fun c =>
    CLib.lookupCombiningClassIn combiningClassTree c.toNat == CLib.lookupCombiningClass c),
  ("DefaultIgnorableTree", fun c =>
    CLib.lookupDefaultIgnorableIn defaultIgnorableTree c.toNat == CLib.lookupDefaultIgnorable c),
  ("NumericTree", fun c =>
    CLib.lookupNumericIn numericTree c.toNat == CLib.lookupNumeric c),
  ("CaseFoldingTree", fun c =>
    CLib.lookupCaseFoldingIn caseFoldingTree c.toNat ==
      (CLib.lookupCaseFoldingLo c).toNat ||| (CLib.lookupCaseFoldingHi c).toNat <<< 64),
  ("DecompositionTree", fun c =>
    CLib.lookupDecompositionIn decompositionTree c.toNat ==
      (CLib.lookupDecompositionLo c).toNat ||| (CLib.lookupDecompositionHi c).toNat <<< 64),
  ("CaseTree", fun c => CLib.lookupCaseIn caseTree c.toNat == CLib.lookupCase c),
  ("PropTree", fun c => CLib.lookupPropIn propTree c.toNat == CLib.lookupProp c),
  ("ScriptTree", fun c => CLib.lookupScriptIn scriptTree c.toNat == CLib.lookupScript c)]

/-- Character for a code point; surrogates are skipped by `main` -/
def Unicode.UnicodeData.char (d : UnicodeData) : Char := Char.ofNat d.code.toNat

def testAlphabetic (d : UnicodeData) : Bool :=
  let v :=
    if d.gc ∈ [.Lu, .Ll, .Lt, .Lm, .Lo, .Nl] then true
    else PropList.isOtherAlphabetic d.code
  v == isAlphabetic d.char

def testBidiClass (d : UnicodeData) : Bool :=
  d.bidi == getBidiClass d.char

def testBidiMirrored (d : UnicodeData) : Bool :=
  d.bidiMirrored == isBidiMirrored d.char

def testCanonicalCombiningClass (d : UnicodeData) : Bool :=
  d.cc == getCanonicalCombiningClass d.char

def testCanonicalDecompositionMapping (d : UnicodeData) : Bool :=
  let l := match d.decomp with
    | some ⟨none, l⟩ => mapping (l.map Char.val)
    | _ => [d.code]
  getCanonicalDecomposition d.char == String.ofList (l.map fun c => Char.ofNat c.toNat)
where
  /-- Each step replaces the first code point by its decomposition, so there are fewer steps than
  code points unless the mappings have a cycle -/
  mapping (l : List UInt32) : List UInt32 := loop 0x110000 l
  loop : Nat → List UInt32 → List UInt32
  | _, [] => unreachable!
  | 0, _ => panic! "cyclic canonical decomposition"
  | fuel + 1, c :: cs =>
    let d := getUnicodeData! c
    match d.decomp with
    | some ⟨none, l⟩ => loop fuel <| l.map Char.val ++ cs
    | _ => c :: cs

def testCased (d : UnicodeData) : Bool :=
  let v :=
    match d.gc with
    | .Lu | .Ll | .Lt => true
    | _ =>
      PropList.isOtherLowercase d.code
        || PropList.isOtherUppercase d.code
  v == isCased d.char

def testCaseFolding (d : UnicodeData) : Bool :=
  let s := (CaseFolding.getSimple? d.code).getD d.code
  let f := match CaseFolding.getFull d.code with
    | #[] => [d.code]
    | f => f.toList
  let f := String.ofList (f.map fun c => Char.ofNat c.toNat)
  let w := String.ofList (withCaseFolding d.char List.cons) == f
  let c := d.char.toString
  getCaseFoldingChar d.char == Char.ofNat s.toNat
    && getCaseFolding d.char == f
    && w
    && test f (c ++ "!") == some (c, "!")
    && test c (f ++ "!") == some (f, "!")
    && (f.length < 2 || test (f.take 1).copy (c ++ "!") == none)
where
  test (pat s : String) : Option (String × String) :=
    matchPrefixCaseInsensitive? pat.toSlice s.toSlice |>.map fun (p, t) => (p.copy, t.copy)

def testCaseMapping (d : UnicodeData) : Bool :=
  let full (m? : Option (Array UInt32)) (c : Char) : List Char :=
    match m? with
    | some m => m.toList.map fun c => Char.ofNat c.toNat
    | none => [c]
  let l := full (SpecialCasing.getLower? d.code) (d.lowercase.getD d.char)
  let t := full (SpecialCasing.getTitle? d.code) (d.titlecase.getD d.char)
  let u := full (SpecialCasing.getUpper? d.code) (d.uppercase.getD d.char)
  getUpperChar d.char == d.uppercase.getD d.char
    && getLowerChar d.char == d.lowercase.getD d.char
      && getTitleChar d.char == d.titlecase.getD d.char
        && withLowercasing d.char List.cons == l
          && withTitlecasing d.char List.cons == t
            && withUppercasing d.char List.cons == u
              && getLower d.char == String.ofList l
                && getTitle d.char == String.ofList t
                  && getUpper d.char == String.ofList u

def testDecompositionMapping (d : UnicodeData) : Bool :=
  d.decomp == getDecompositionMapping? d.char

def testDefaultIgnorableCodePoint (d : UnicodeData) : Bool :=
  let v :=
    d.gc == .Cf
      || PropList.isOtherDefaultIgnorableCodePoint d.code
        || PropList.isVariationSelector d.code
  let v := v
    && !(0xFFF9 ≤ d.code && d.code ≤ 0xFFFB)
      && !(0x13430 ≤ d.code && d.code ≤ 0x1343F)
        && !PropList.isWhiteSpace d.code
          && !PropList.isPrependedConcatenationMark d.code
  v == isDefaultIgnorableCodePoint d.char

def testGeneralCategory (d : UnicodeData) : Bool :=
  d.gc == getGC d.char

def testLowercase (d : UnicodeData) : Bool :=
  let v :=
    match d.gc with
    | .Ll => true
    | _ => PropList.isOtherLowercase d.code
  v == isLowercase d.char

def testMath (d : UnicodeData) : Bool :=
  let v :=
    match d.gc with
    | .Sm => true
    | _ => PropList.isOtherMath d.code
  v == isMath d.char

def testName (d : UnicodeData) : Bool :=
  d.name == getName d.char

def testNoncharacterCodePoint (d : UnicodeData) : Bool :=
  PropList.isNoncharacterCodePoint d.code == isNoncharacterCodePoint d.char

def testNumericValue (d : UnicodeData) : Bool :=
  let c := d.char
  -- `isNumeric` also covers Han ideographs whose numeric values are only
  -- listed in the Unihan database, which is not available here
  let numeric := isNumeric c == d.numeric.isSome
    || (isNumeric c && (getScript c).toAbbrev == "Hani")
  match d.numeric with
  | some (.decimal v) =>
    let first := Char.ofNat (d.code.toNat - v.val)
    numeric && isDigit c && isDecimal c && getDigit? c == some v
      && getDecimalRange? c == some (first, Char.ofNat (first.toNat + 9))
  | some (.digit v) =>
    numeric && isDigit c && !isDecimal c && getDigit? c == some v
      && getDecimalRange? c == none
  | _ =>
    numeric && !isDigit c && !isDecimal c && getDigit? c == none
      && getDecimalRange? c == none

def testUppercase (d : UnicodeData) : Bool :=
  let v :=
    match d.gc with
    | .Lu => true
    | _ => PropList.isOtherUppercase d.code
  v == isUppercase d.char

def testIDStart (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isIDStart d.code == isIDStart d.char

def testIDContinue (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isIDContinue d.code == isIDContinue d.char

def testXIDStart (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isXIDStart d.code == isXIDStart d.char

def testXIDContinue (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isXIDContinue d.code == isXIDContinue d.char

def testIDCompatMathStart (d : UnicodeData) : Bool :=
  PropList.isIDCompatMathStart d.code == isIDCompatMathStart d.char

def testIDCompatMathContinue (d : UnicodeData) : Bool :=
  PropList.isIDCompatMathContinue d.code == isIDCompatMathContinue d.char

def testPatternSyntax (d : UnicodeData) : Bool :=
  PropList.isPatternSyntax d.code == isPatternSyntax d.char

def testPatternWhiteSpace (d : UnicodeData) : Bool :=
  PropList.isPatternWhiteSpace d.code == isPatternWhiteSpace d.char

def testDash (d : UnicodeData) : Bool :=
  PropList.isDash d.code == isDash d.char

def testDeprecated (d : UnicodeData) : Bool :=
  PropList.isDeprecated d.code == isDeprecated d.char

def testDiacritic (d : UnicodeData) : Bool :=
  PropList.isDiacritic d.code == isDiacritic d.char

def testExtender (d : UnicodeData) : Bool :=
  PropList.isExtender d.code == isExtender d.char

def testHyphen (d : UnicodeData) : Bool :=
  PropList.isHyphen d.code == isHyphen d.char

def testIDSBinaryOperator (d : UnicodeData) : Bool :=
  PropList.isIDSBinaryOperator d.code == isIDSBinaryOperator d.char

def testIDSTrinaryOperator (d : UnicodeData) : Bool :=
  PropList.isIDSTrinaryOperator d.code == isIDSTrinaryOperator d.char

def testIDSUnaryOperator (d : UnicodeData) : Bool :=
  PropList.isIDSUnaryOperator d.code == isIDSUnaryOperator d.char

def testIdeographic (d : UnicodeData) : Bool :=
  PropList.isIdeographic d.code == isIdeographic d.char

def testLogicalOrderException (d : UnicodeData) : Bool :=
  PropList.isLogicalOrderException d.code == isLogicalOrderException d.char

def testModifierCombiningMark (d : UnicodeData) : Bool :=
  PropList.isModifierCombiningMark d.code == isModifierCombiningMark d.char

def testPrependedConcatenationMark (d : UnicodeData) : Bool :=
  PropList.isPrependedConcatenationMark d.code == isPrependedConcatenationMark d.char

def testQuotationMark (d : UnicodeData) : Bool :=
  PropList.isQuotationMark d.code == isQuotationMark d.char

def testRadical (d : UnicodeData) : Bool :=
  PropList.isRadical d.code == isRadical d.char

def testSentenceTerminal (d : UnicodeData) : Bool :=
  PropList.isSentenceTerminal d.code == isSentenceTerminal d.char

def testSoftDotted (d : UnicodeData) : Bool :=
  PropList.isSoftDotted d.code == isSoftDotted d.char

def testTerminalPunctuation (d : UnicodeData) : Bool :=
  PropList.isTerminalPunctuation d.code == isTerminalPunctuation d.char

def testUnifiedIdeograph (d : UnicodeData) : Bool :=
  PropList.isUnifiedIdeograph d.code == isUnifiedIdeograph d.char

def testASCIIHexDigit (d : UnicodeData) : Bool :=
  PropList.isASCIIHexDigit d.code == isASCIIHexDigit d.char

def testJoinControl (d : UnicodeData) : Bool :=
  PropList.isJoinControl d.code == isJoinControl d.char

def testRegionalIndicator (d : UnicodeData) : Bool :=
  PropList.isRegionalIndicator d.code == isRegionalIndicator d.char

def testVariationSelector (d : UnicodeData) : Bool :=
  PropList.isVariationSelector d.code == isVariationSelector d.char

def testBidiControl (d : UnicodeData) : Bool :=
  PropList.isBidiControl d.code == isBidiControl d.char

def testHexDigit (d : UnicodeData) : Bool :=
  PropList.isHexDigit d.code == isHexDigit d.char

def testGraphemeExtend (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isGraphemeExtend d.code == isGraphemeExtend d.char

def testGraphemeBase (d : UnicodeData) : Bool :=
  DerivedCoreProperties.isGraphemeBase d.code == isGraphemeBase d.char

def testWhiteSpace (d : UnicodeData) : Bool :=
  PropList.isWhiteSpace d.code == isWhiteSpace d.char

def testScript (d : UnicodeData) : Bool :=
  Scripts.get d.code == getScript d.char

def testScriptExtensions (d : UnicodeData) : Bool :=
  let scx := ScriptExtensions.get d.code
  let v := getScriptSet d.char
  v.toArray.all scx.contains && scx.all v.contains

def tests : Array (String × (UnicodeData → Bool)) := #[
  ("ASCII_Hex_Digit", testASCIIHexDigit),
  ("Alphabetic", testAlphabetic),
  ("Bidi_Class", testBidiClass),
  ("Bidi_Control", testBidiControl),
  ("Bidi_Mirrored", testBidiMirrored),
  ("Canonical_Combining_Class", testCanonicalCombiningClass),
  ("Canonical_Decomposition_Mapping", testCanonicalDecompositionMapping),
  ("Case_Folding", testCaseFolding),
  ("Case_Mapping", testCaseMapping),
  ("Cased", testCased),
  ("Dash", testDash),
  ("Decomposition_Mapping", testDecompositionMapping),
  ("Default_Ignorable_Code_Point", testDefaultIgnorableCodePoint),
  ("Deprecated", testDeprecated),
  ("Diacritic", testDiacritic),
  ("Extender", testExtender),
  ("General_Category", testGeneralCategory),
  ("Grapheme_Base", testGraphemeBase),
  ("Grapheme_Extend", testGraphemeExtend),
  ("Hex_Digit", testHexDigit),
  ("Hyphen", testHyphen),
  ("IDS_Binary_Operator", testIDSBinaryOperator),
  ("IDS_Trinary_Operator", testIDSTrinaryOperator),
  ("IDS_Unary_Operator", testIDSUnaryOperator),
  ("ID_Compat_Math_Continue", testIDCompatMathContinue),
  ("ID_Compat_Math_Start", testIDCompatMathStart),
  ("ID_Continue", testIDContinue),
  ("ID_Start", testIDStart),
  ("Ideographic", testIdeographic),
  ("Join_Control", testJoinControl),
  ("Logical_Order_Exception", testLogicalOrderException),
  ("Lowercase", testLowercase),
  ("Math", testMath),
  ("Modifier_Combining_Mark", testModifierCombiningMark),
  ("Name", testName),
  ("Noncharacter_Code_Point", testNoncharacterCodePoint),
  ("Numeric_Value", testNumericValue),
  ("Pattern_Syntax", testPatternSyntax),
  ("Pattern_White_Space", testPatternWhiteSpace),
  ("Prepended_Concatenation_Mark", testPrependedConcatenationMark),
  ("Quotation_Mark", testQuotationMark),
  ("Radical", testRadical),
  ("Regional_Indicator", testRegionalIndicator),
  ("Script", testScript),
  ("Script_Extensions", testScriptExtensions),
  ("Sentence_Terminal", testSentenceTerminal),
  ("Soft_Dotted", testSoftDotted),
  ("Terminal_Punctuation", testTerminalPunctuation),
  ("Unified_Ideograph", testUnifiedIdeograph),
  ("Uppercase", testUppercase),
  ("Variation_Selector", testVariationSelector),
  ("White_Space", testWhiteSpace),
  ("XID_Continue", testXIDContinue),
  ("XID_Start", testXIDStart)]

public def main (args : List String) : IO UInt32 := do
  let args := if args.isEmpty then tests.map Prod.fst ++ treeTests.map Prod.fst else args.toArray
  let stream : UnicodeDataStream := {}
  let mut err : UInt32 := 0
  for (name, test) in treeTests do
    if name ∈ args then
      for n in [0:0x110000] do
        if !test n.toUInt32 then
          err := 1
          IO.println s!"Error: {name} {toHexStringRaw n.toUInt32}"
  for d in stream do
    -- surrogate code points are not characters
    if d.gc == .Cs then continue
    for t in tests do
      if t.1 ∈ args && !t.2 d then
        err := 1
        IO.println s!"Error: {t.1} {toHexStringRaw d.code}"
  return err

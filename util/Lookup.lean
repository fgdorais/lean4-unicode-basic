/-
Copyright © 2023-2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import UnicodeBasic
import Cli
import Lean.Data.Json

open Unicode Cli Lean

/-! Command line tool to look up the Unicode properties of characters -/

/-- Long name of a general category, as in `PropertyValueAliases.txt` -/
def gcName (gc : GC) : String :=
  match gc.toAbbrev! with
  | "Lu" => "Uppercase_Letter"
  | "Ll" => "Lowercase_Letter"
  | "Lt" => "Titlecase_Letter"
  | "Lm" => "Modifier_Letter"
  | "Lo" => "Other_Letter"
  | "Mn" => "Nonspacing_Mark"
  | "Mc" => "Spacing_Mark"
  | "Me" => "Enclosing_Mark"
  | "Nd" => "Decimal_Number"
  | "Nl" => "Letter_Number"
  | "No" => "Other_Number"
  | "Pc" => "Connector_Punctuation"
  | "Pd" => "Dash_Punctuation"
  | "Ps" => "Open_Punctuation"
  | "Pe" => "Close_Punctuation"
  | "Pi" => "Initial_Punctuation"
  | "Pf" => "Final_Punctuation"
  | "Po" => "Other_Punctuation"
  | "Sm" => "Math_Symbol"
  | "Sc" => "Currency_Symbol"
  | "Sk" => "Modifier_Symbol"
  | "So" => "Other_Symbol"
  | "Zs" => "Space_Separator"
  | "Zl" => "Line_Separator"
  | "Zp" => "Paragraph_Separator"
  | "Cc" => "Control"
  | "Cf" => "Format"
  | "Cs" => "Surrogate"
  | "Co" => "Private_Use"
  | _ => "Unassigned"

/-- Long name of a bidi class, as in `PropertyValueAliases.txt` -/
def bidiName : BidiClass → String
  | .leftToRight => "Left_To_Right"
  | .rightToLeft => "Right_To_Left"
  | .arabicLetter => "Arabic_Letter"
  | .europeanNumber => "European_Number"
  | .europeanSeparator => "European_Separator"
  | .europeanTerminator => "European_Terminator"
  | .arabicNumber => "Arabic_Number"
  | .commonSeparator => "Common_Separator"
  | .nonspacingMark => "Nonspacing_Mark"
  | .boundaryNeutral => "Boundary_Neutral"
  | .paragraphSeparator => "Paragraph_Separator"
  | .segmentSeparator => "Segment_Separator"
  | .whiteSpace => "White_Space"
  | .otherNeutral => "Other_Neutral"
  | .leftToRightEmbedding => "Left_To_Right_Embedding"
  | .leftToRightOverride => "Left_To_Right_Override"
  | .rightToLeftEmbedding => "Right_To_Left_Embedding"
  | .rightToLeftOverride => "Right_To_Left_Override"
  | .popDirectionalFormat => "Pop_Directional_Format"
  | .leftToRightIsolate => "Left_To_Right_Isolate"
  | .rightToLeftIsolate => "Right_To_Left_Isolate"
  | .firstStrongIsolate => "First_Strong_Isolate"
  | .popDirectionalIsolate => "Pop_Directional_Isolate"

/-- Binary properties, in the order of `PropList.txt` then `DerivedCoreProperties.txt` -/
def binaryProperties : List (String × (Char → Bool)) := [
  ("White_Space", isWhiteSpace),
  ("Bidi_Control", isBidiControl),
  ("Join_Control", isJoinControl),
  ("Dash", isDash),
  ("Hyphen", isHyphen),
  ("Quotation_Mark", isQuotationMark),
  ("Terminal_Punctuation", isTerminalPunctuation),
  ("Hex_Digit", isHexDigit),
  ("ASCII_Hex_Digit", isASCIIHexDigit),
  ("Ideographic", isIdeographic),
  ("Diacritic", isDiacritic),
  ("Extender", isExtender),
  ("Noncharacter_Code_Point", isNoncharacterCodePoint),
  ("IDS_Binary_Operator", isIDSBinaryOperator),
  ("IDS_Trinary_Operator", isIDSTrinaryOperator),
  ("IDS_Unary_Operator", isIDSUnaryOperator),
  ("Radical", isRadical),
  ("Unified_Ideograph", isUnifiedIdeograph),
  ("Deprecated", isDeprecated),
  ("Soft_Dotted", isSoftDotted),
  ("Logical_Order_Exception", isLogicalOrderException),
  ("Sentence_Terminal", isSentenceTerminal),
  ("Variation_Selector", isVariationSelector),
  ("Pattern_White_Space", isPatternWhiteSpace),
  ("Pattern_Syntax", isPatternSyntax),
  ("Prepended_Concatenation_Mark", isPrependedConcatenationMark),
  ("Regional_Indicator", isRegionalIndicator),
  ("ID_Compat_Math_Start", isIDCompatMathStart),
  ("ID_Compat_Math_Continue", isIDCompatMathContinue),
  ("Modifier_Combining_Mark", isModifierCombiningMark),
  ("Math", isMath),
  ("Alphabetic", isAlphabetic),
  ("Lowercase", isLowercase),
  ("Uppercase", isUppercase),
  ("Cased", isCased),
  ("Case_Ignorable", isCaseIgnorable),
  ("ID_Start", isIDStart),
  ("ID_Continue", isIDContinue),
  ("XID_Start", isXIDStart),
  ("XID_Continue", isXIDContinue),
  ("Default_Ignorable_Code_Point", isDefaultIgnorableCodePoint),
  ("Grapheme_Extend", isGraphemeExtend),
  ("Grapheme_Base", isGraphemeBase)]

/-- Code point followed by the character itself when it is safe to print -/
def showChar (c : Char) : String :=
  let code := toHexString c.val
  if c ∈ GC.L ||| GC.N ||| GC.P ||| GC.S then
    s!"{code} {c}"
  else if c ∈ GC.M then
    -- show combining marks on a dotted circle
    s!"{code} ◌{c}"
  else
    code

/-- Code points of a string, followed by the string itself when it is safe to print -/
def showString (s : String) : String :=
  let codes := " ".intercalate (s.toList.map (toHexString ·.val))
  if s.all fun c => c ∈ GC.L ||| GC.M ||| GC.N ||| GC.P ||| GC.S then
    s!"{codes} \"{s}\""
  else
    codes

/-- Bytes in uppercase hexadecimal, separated by spaces -/
def showBytes (bytes : List Nat) (width : Nat) : String :=
  " ".intercalate <| bytes.map fun b =>
    let s := (String.ofList (Nat.toDigits 16 b)).toUpper
    String.ofList (List.replicate (width - s.length) '0') ++ s

/-- Split words into lines of at most `width` characters -/
def wrap (words : List String) (width : Nat) : List String := Id.run do
  let mut lines := #[]
  let mut line := ""
  for w in words do
    if line.isEmpty then
      line := w
    else if line.length + 1 + w.length ≤ width then
      line := line ++ " " ++ w
    else
      lines := lines.push line
      line := w
  unless line.isEmpty do
    lines := lines.push line
  return lines.toList

/-- Format of the numeric value of a character, if any -/
def numericValue? (c : Char) : Option String :=
  match lookupNumericValue c.val with
  | some (.decimal d) => some s!"{d} (Decimal)"
  | some (.digit d) => some s!"{d} (Digit)"
  | some (.numeric n none) => some s!"{n} (Numeric)"
  | some (.numeric n (some d)) => some s!"{n}/{d} (Numeric)"
  | none => if isNumeric c then some "(Numeric, value from Unihan)" else none

/-- Print a field: label in a fixed width column, then value -/
def field (label value : String) : IO Unit :=
  IO.println s!"  {label}{String.ofList (List.replicate (20 - label.length) ' ')}{value}"

/-- One line summary of a character -/
def printShort (c : Char) : IO Unit := do
  let gc := (getGC c).toAbbrev!
  IO.println s!"{showChar c}  {gc}  {(getScript c).toAbbrev}  {getName c}"

/-- Full description of a character

  With `all := false`, fields that have their default value are left out. -/
def printFull (c : Char) (all : Bool) : IO Unit := do
  IO.println s!"{showChar c}  {getName c}"
  let gc := getGC c
  field "General_Category" s!"{gc.toAbbrev!} ({gcName gc})"
  let sc := getScript c
  let scName := (getScriptName? sc).getD "Unknown"
  field "Script" s!"{sc.toAbbrev} ({scName})"
  let scx := getScriptSet c
  if all || scx.toList != [sc] then
    field "Script_Extensions" scx.toAbbrev
  let bidi := getBidiClass c
  let mirrored := if isBidiMirrored c then ", mirrored" else ""
  field "Bidi_Class" s!"{bidi.toAbbrev} ({bidiName bidi}){mirrored}"
  let ccc := getCanonicalCombiningClass c
  if all || ccc != 0 then
    field "Combining_Class" (toString ccc)
  match getDecompositionMapping? c with
  | some ⟨none, m⟩ => field "Decomposition" s!"{showString (String.ofList m)} (canonical)"
  | some ⟨some t, m⟩ => field "Decomposition" s!"{t} {showString (String.ofList m)}"
  | none => if all then field "Decomposition" "none"
  match numericValue? c with
  | some v => field "Numeric_Value" v
  | none => if all then field "Numeric_Value" "none"
  -- titlecase usually matches uppercase, and case folding usually matches lowercase
  for (label, full, simple, usual) in [
      ("Uppercase", getUpper c, getUpperChar c, c.toString),
      ("Lowercase", getLower c, getLowerChar c, c.toString),
      ("Titlecase", getTitle c, getTitleChar c, getUpper c),
      ("Case_Folding", getCaseFolding c, getCaseFoldingChar c, getLower c)] do
    if all || full != usual then
      let note := if full.length > 1 then s!" (simple: {showChar simple})" else ""
      field label (showString full ++ note)
  let props := binaryProperties.filterMap fun (name, p) => if p c then some name else none
  match wrap props 58 with
  | [] => if all then field "Properties" "none"
  | l :: ls =>
    field "Properties" l
    for l in ls do field "" l
  if all then
    field "UTF-8" (showBytes (String.utf8EncodeCharFast c |>.map (·.toNat)) 2)
    let units :=
      if c.val < 0x10000 then [c.toNat]
      else [0xD800 + ((c.toNat - 0x10000) >>> 10), 0xDC00 + ((c.toNat - 0x10000) &&& 0x3FF)]
    field "UTF-16" (showBytes units 4)

/-- Long name of a decomposition type, as in `PropertyValueAliases.txt` -/
def decompositionType : Option CompatibilityTag → String
  | none => "Canonical"
  | some .font => "Font"
  | some .noBreak => "Nobreak"
  | some .initial => "Initial"
  | some .medial => "Medial"
  | some .final => "Final"
  | some .isolated => "Isolated"
  | some .circle => "Circle"
  | some .super => "Super"
  | some .sub => "Sub"
  | some .vertical => "Vertical"
  | some .wide => "Wide"
  | some .narrow => "Narrow"
  | some .small => "Small"
  | some .square => "Square"
  | some .fraction => "Fraction"
  | some .compat => "Compat"

/-- JSON array of the code points of a string -/
def jsonCodes (s : String) : Json :=
  Json.arr <| s.toList.toArray.map fun c => Json.str (toHexString c.val)

/-- JSON object describing a character, with every field present -/
def toJson (c : Char) : Json :=
  let sc := getScript c
  let (decompType, decompMap) := match getDecompositionMapping? c with
    | some ⟨t, m⟩ => (Json.str (decompositionType t), jsonCodes (String.ofList m))
    | none => (Json.str "None", jsonCodes c.toString)
  let (numType, numValue) : String × Json := match lookupNumericValue c.val with
    | some (.decimal d) => ("Decimal", Json.str (toString d))
    | some (.digit d) => ("Digit", Json.str (toString d))
    | some (.numeric n none) => ("Numeric", Json.str (toString n))
    | some (.numeric n (some d)) => ("Numeric", Json.str s!"{n}/{d}")
    | none => if isNumeric c then ("Numeric", Json.null) else ("None", Json.null)
  let props := binaryProperties.filterMap fun (name, p) => if p c then some (Json.str name) else none
  -- the `Name` property is empty where `getName` returns a code point label
  let name := getName c
  let name := if name.startsWith "<" then "" else name
  Json.mkObj [
    ("code", toHexString c.val),
    ("char", c.toString),
    ("Name", name),
    ("General_Category", (getGC c).toAbbrev!),
    ("Script", sc.toAbbrev),
    ("Script_Extensions", Json.arr <| (getScriptSet c).toArray.map (Json.str ·.toAbbrev)),
    ("Bidi_Class", (getBidiClass c).toAbbrev),
    ("Bidi_Mirrored", isBidiMirrored c),
    ("Canonical_Combining_Class", getCanonicalCombiningClass c),
    ("Decomposition_Type", decompType),
    ("Decomposition_Mapping", decompMap),
    ("Numeric_Type", numType),
    ("Numeric_Value", numValue),
    ("Uppercase_Mapping", jsonCodes (getUpper c)),
    ("Lowercase_Mapping", jsonCodes (getLower c)),
    ("Titlecase_Mapping", jsonCodes (getTitle c)),
    ("Case_Folding", jsonCodes (getCaseFolding c)),
    ("Simple_Uppercase_Mapping", toHexString (getUpperChar c).val),
    ("Simple_Lowercase_Mapping", toHexString (getLowerChar c).val),
    ("Simple_Titlecase_Mapping", toHexString (getTitleChar c).val),
    ("Simple_Case_Folding", toHexString (getCaseFoldingChar c).val),
    ("Properties", Json.arr props.toArray)]

/-- Print a character as one line of JSON -/
def printJson (c : Char) : IO Unit :=
  IO.println (toJson c).compress

/-- What an argument asks to look up -/
inductive Query
  /-- Each character of a string -/
  | text (s : String)
  /-- A range of code points -/
  | range (lo hi : UInt32)
  /-- Something that looks like a code point or range, but is not one -/
  | invalid

/-- Check for a hexadecimal prefix: `U+` or `0x` -/
def hasHexPrefix (s : String) : Bool :=
  s.startsWith "U+" || s.startsWith "u+" || s.startsWith "0x" || s.startsWith "0X"

/-- Parse a code point: `U+XXXX`, `0xXXXX` or a decimal number -/
def parseCode? (s : String) : Option UInt32 :=
  if hasHexPrefix s then
    ofHexString? (s.drop 2)
  else if s.length > 1 then
    s.toNat? >>= fun n => if n < 0x110000 then some n.toUInt32 else none
  else
    none

/-- Parse an argument -/
def parseQuery (s : String) (text : Bool) : Query :=
  if text then .text s else
  -- a range endpoint may also be a single character, as in `a..z`
  let endpoint? (s : String) := parseCode? s <|> (if s.length == 1 then some s.front.val else none)
  match s.splitOn ".." with
  | [lo, hi] =>
    match endpoint? lo, endpoint? hi with
    | some lo, some hi => if lo ≤ hi then .range lo hi else .invalid
    | _, _ => if hasHexPrefix lo || hasHexPrefix hi then .invalid else .text s
  | _ =>
    match parseCode? s with
    | some c => .range c c
    | none => if hasHexPrefix s then .invalid else .text s

/-- Look up a code point -/
def lookupCode (code : UInt32) (print : Char → IO Unit) (json : Bool) : IO Unit := do
  if h : code.IsValidChar then
    print ⟨code, h⟩
  else
    let error := if code ≤ Unicode.max then "surrogate" else "out of range"
    if json then
      IO.println (Json.mkObj [("code", toHexString code), ("error", error)]).compress
    else if code ≤ Unicode.max then
      IO.println s!"{toHexString code}  <surrogate-{toHexStringRaw code}> (not a character)"
    else
      IO.println s!"{toHexString code}  (out of range)"

/-- Search names: all words must occur, case insensitive -/
def searchNames (words : Array String) (print : Char → IO Unit) : IO Bool := do
  let words := words.toList.map String.toUpper
  let mut found := false
  for i in [:0x110000] do
    if h : i.toUInt32.IsValidChar then
      let c : Char := ⟨i.toUInt32, h⟩
      let name := getName c
      if !name.startsWith "<" && words.all (name.contains ·) then
        print c
        found := true
  return found

/-- Main command handler -/
def run (p : Parsed) : IO UInt32 := do
  let args := p.variableArgsAs! String
  if args.isEmpty then
    p.printHelp
    return 1
  let json := p.hasFlag "json"
  let print : Char → IO Unit :=
    if json then printJson
    else if p.hasFlag "short" then printShort
    else (printFull · (p.hasFlag "all"))
  if p.hasFlag "name" then
    if ← searchNames args (if json || p.hasFlag "all" then print else printShort) then
      return 0
    IO.eprintln "no character name contains all the given words"
    return 1
  let mut first := true
  for arg in args do
    let codes : Array UInt32 ← match parseQuery arg (p.hasFlag "text") with
      | .text s => pure <| s.toList.toArray.map Char.val
      | .range lo hi => pure <| (List.range (hi.toNat + 1 - lo.toNat)).toArray.map (lo + ·.toUInt32)
      | .invalid =>
        IO.eprintln s!"invalid code point or range: {arg}"
        return 1
    for code in codes do
      unless first || json || p.hasFlag "short" do IO.println ""
      first := false
      lookupCode code print json
  return 0

/-- Command line interface -/
def lookupCmd : Cmd := `[Cli|
  lookup VIA run;
  "Look up the Unicode properties of characters.\n\n\
   Each argument is a code point (U+00E9, 0xE9 or 233), a range of code points \
   (U+0041..U+005A or A..Z) or text, whose characters are looked up one by one. \
   By default, only properties that differ from their default value are shown."

  FLAGS:
    a, all;   "Show all properties, including those with default values, and the encodings."
    s, short; "Show one line per character: code point, category, script and name."
    t, text;  "Treat every argument as text, even if it looks like a code point."
    n, name;  "Search for characters whose name contains all the given words."
    j, json;  "Print one JSON object per line for each character, with every property."

  ARGS:
    ...inputs : String; "Code points, ranges, text, or name words with --name."
]

/-- Run the `lookup` command line tool -/
public def main (args : List String) : IO UInt32 :=
  lookupCmd.validate args

import Lean.Server.References
import ProofGraph.Axioms
import ProofGraph.Population

/-!
# The law modules that nothing needs

`unneeded` finds two groups of modules of the law graph: those that nothing needs, and those that
only claims beside a headline need. Every other module has a root or a file outside the graph that
needs it. The roots are the headlines, the top nodes of the requirements and the planned goals.
`importOnly` finds, among the modules that stay, those that only an import by a file outside keeps.
`tools/Drivers/Unneeded.lean` prints the three groups (`make unneeded`), and
`tools/Drivers/SemanticsControls.lean` holds the controls.

A module is needed when a needed module uses one of its declarations, in a statement or in a proof.
The graph is one of modules and not of declarations, since a module stays or goes whole. So the
listed modules can go together: no module that stays uses a declaration of one.

A proof names each lemma that it uses. It does not name a search bank that found nothing, a
command, or a lemma that a tactic finds by its name. So a module also stays in three cases. A file
outside the graph imports it. It holds a command or a tactic. A module that holds one imports it.

A tag, a docstring and a comment keep nothing, and neither does a command that a module runs. The
list is a measure and no proof, and it is no leave to delete: a ruling and a build of the batteries
come first.
-/
namespace ProofGraph
open Lean

/-- What the files outside the law graph take from it. -/
structure Outside where
  /-- the declarations that the batteries and the tools name, from Lean's reference files -/
  names : Std.HashSet Name := {}
  /-- the modules that they import: an import with no name is there for a bank or a command -/
  imports : Std.HashSet Name := {}
  /-- the names in code spans of the frozen contracts, as they are written -/
  contracts : Std.HashSet String := {}
  /-- the files with no reference file: what they take is not known, so a list would be too long -/
  unread : Array System.FilePath := #[]
  deriving Inhabited

/-- Whether a contract's word can name a declaration: a word alone, such as `step`, names none. -/
def contractName (word : String) : Bool := word.contains '_' || word.contains '.'

/-- The names in the code spans of a contract. -/
def contractNames (text : String) : List String :=
  let spans := (text.splitOn "`").zipIdx.filterMap fun (s, i) => if i % 2 == 1 then some s else none
  let inName (c : Char) : Bool := c.isAlphanum || "_.'!?₀₁₂₃₄₅₆₇₈₉".contains c
  spans.flatMap fun s =>
    ((s.map fun c => if inName c then c else ' ').splitOn " ").filter contractName

/-- The Lean files outside the graph that no Lake library builds, each with the reason why its uses
need no reading. A path that ends in `/` is a folder. -/
def notBuilt : List (String × String) := [
  ("tools/Effect4Gen/guards/",
    "text that the generators copy into a generated file, and that file is built"),
  ("tools/Effect4Gen/Driver.lean",
    "the generators' script, which `lake env lean --run` runs; it imports nothing of the project"),
  ("tools/BankCensusRun.lean",
    "one command over the whole graph, for `make bank-census`; it names no declaration")]

/-- The Lean files outside the graph that a Lake library builds, each with the place of its
reference file under `build`. -/
def outsideFiles (build : System.FilePath) : IO (Array (System.FilePath × System.FilePath)) := do
  let mut out := #[]
  for (folder, root) in [("Test", "."), ("tools", "tools"), ("examples", "examples"),
      ("src/OCaml5", "src")] do
    for file in ← System.FilePath.walkDir folder do
      let path := file.toString
      if file.extension != some "lean" || path.startsWith "Test/fixtures/" then continue
      let excepted := notBuilt.any fun (p, _) =>
        if p.endsWith "/" then path.startsWith p else path == p
      if excepted then continue
      let parts := file.components.drop (if root == "." then 0 else 1)
      out := out.push (file, (parts.foldl (· / ·) build).withExtension "ilean")
  return out

/-- Read what the files outside take: `build` holds one reference file for each built module. -/
def readOutside (build : System.FilePath := ".lake/build/lib/lean") : IO Outside := do
  let mut out : Outside := {}
  for file in ← System.FilePath.walkDir "Test/contracts" do
    if file.extension == some "md" then
      let words := contractNames (← IO.FS.readFile file)
      out := { out with contracts := out.contracts.insertMany words }
  for (file, ref) in ← outsideFiles build do
    unless ← ref.pathExists do
      out := { out with unread := out.unread.push file }
      continue
    let ilean ← Server.Ilean.load ref
    out := { out with
      imports := out.imports.insertMany (ilean.directImports.map (·.module.toName))
      names := ilean.references.foldl (init := out.names) fun names ref _ =>
        match ref with
        | .const _ name => names.insert name.toName
        | .fvar .. => names }
  return out

/-- Whether a declaration is a command's or a tactic's: its type names a type of Lean itself. -/
def isInstrument (env : Environment) (c : Name) : Bool :=
  (env.find? c).any fun ci => ci.type.getUsedConstants.any ((`Lean).isPrefixOf ·)

/-- One module of the graph. -/
structure ModuleUses where
  module : Name
  /-- the declarations that an author wrote -/
  authored : Array Name
  /-- the modules of the graph whose declarations it uses -/
  uses : Array Name
  /-- it holds a command or a tactic, or a module that holds one imports it -/
  instrument : Bool := false

/-- The modules under `graph` that declare something, in the order of the imports. -/
def modulesUnder (env : Environment) (graph : Name) : Array ModuleUses := Id.run do
  let modules := env.header.moduleNames
  let inside : Array Bool := modules.map graph.isPrefixOf
  let mut out : Array ModuleUses := #[]
  let mut instruments : Std.HashSet Name := {}
  for h : i in [0:modules.size] do
    unless inside[i]! do continue
    let data := env.header.moduleData[i]!
    let authored := data.constNames.filter (!isAuxiliary env ·)
    let mut used : Std.HashSet Nat := {}
    for c in data.constNames do
      for d in (env.find? c).elim #[] usedConstantsOf do
        if let some j := env.getModuleIdxFor? d then
          if inside[j.toNat]! && j.toNat != i then used := used.insert j.toNat
    if authored.any (isInstrument env) then
      instruments := (instruments.insert modules[i]).insertMany (data.imports.map (·.module))
    out := out.push { module := modules[i], authored, uses := used.toArray.map (modules[·]!) }
  let held := instruments
  return (out.filter (!·.authored.isEmpty)).map fun m =>
    { m with instrument := held.contains m.module }

/-- Whether a name of the files outside, or of a contract, is this declaration. Two instruments find
a lemma by the form of its name: the traversal census a fold's connector
(`src/Effect4/Laws/Auto/Traversals.lean`), and `authoring_scoped` a builder's scope lemma. -/
def Outside.uses (out : Outside) (c : Name) : Bool :=
  let parts := c.toString.splitOn "."
  out.names.contains c || parts.getLast?.any (fun s => s == "eq_cata" || s.endsWith "_scoped") ||
    (List.range parts.length).any fun k =>
      let word := ".".intercalate (parts.drop k)
      contractName word && out.contracts.contains word

/-- The modules that no root and no file outside needs. -/
structure Unneeded where
  /-- the modules that nothing needs -/
  byNothing : Array Name := #[]
  /-- the modules that only claims beside a headline need, each with those claims -/
  byBeside : Array (Name × Array String) := #[]
  deriving BEq, Repr

/-- The modules under `graph` that neither `roots` nor the files outside need. `beside` holds the
claims beside a headline, each with its theorem. -/
def unneeded (env : Environment) (graph : Name) (roots : Array Name)
    (beside : Array (String × Name)) (out : Outside) : Unneeded := Id.run do
  let modules := modulesUnder env graph
  let uses : Std.HashMap Name (Array Name) := modules.foldl (fun m x => m.insert x.module x.uses) {}
  let moduleOf (c : Name) : Array Name :=
    ((env.getModuleIdxFor? c).bind (env.header.moduleNames[·.toNat]?)).toArray
  -- a module enters the work once, so the count of modules bounds the loop
  let needs (start : Array Name) : Std.HashSet Name := Id.run do
    let mut seen : Std.HashSet Name := .ofArray start
    let mut work := seen.toArray
    for i in [0:modules.size + start.size] do
      let some m := work[i]? | break
      for d in uses.getD m #[] do
        unless seen.contains d do
          seen := seen.insert d
          work := work.push d
    return seen
  let kept := modules.filter fun m =>
    m.instrument || out.imports.contains m.module || m.authored.any out.uses
  let base := needs (kept.map (·.module) ++ roots.flatMap moduleOf)
  let claims := beside.map fun (id, w) => (id, needs (moduleOf w))
  let mut answer : Unneeded := {}
  for m in modules do
    if base.contains m.module then continue
    let ids := claims.filterMap fun (id, reached) =>
      if reached.contains m.module then some id else none
    answer := if ids.isEmpty then { answer with byNothing := answer.byNothing.push m.module }
      else { answer with byBeside := answer.byBeside.push (m.module, ids) }
  return answer

/-- The modules that only an import by a file outside keeps, straight or through a module that uses
them: with no such import, `unneeded` lists them. Each stands with the claims beside a headline that
need it. An import can be there for a bank, for a command or for nothing, and this measure does not
tell which. -/
def importOnly (env : Environment) (graph : Name) (roots : Array Name)
    (beside : Array (String × Name)) (out : Outside) : Array (Name × Array String) :=
  let listed (out : Outside) : Array (Name × Array String) :=
    let answer := unneeded env graph roots beside out
    answer.byNothing.map (·, #[]) ++ answer.byBeside
  let now : Std.HashSet Name := .ofArray ((listed out).map (·.1))
  (listed { out with imports := {} }).filter fun (m, _) => !now.contains m

end ProofGraph

import Effect4.Api.Codegen
import Effect4.Program.Authoring.Sugar
import Effect4.Laws.Program.Authoring.Sugar
import Effect4.Codegen.Authoring.Forms
import Effect4.Laws.Program.Authoring.Forms
import Effect4.Program.Authoring.Atoms
import Effect4.Laws.Program.Authoring.Atoms
import Test.Program.LayerSharingContract

/-!
# Authoring contract — programs written by name elaborate to the trees written by level

`src/Effect4/Program/Authoring.lean` lifts the constructors of `Eff` through a scope of names
(DI-83). This battery pins, for every binding construct an author may write, that the named
program elaborates to exactly the positional tree an author would otherwise count out, that
the tree types under the native signature, and that it runs. Refusals are pinned at their
paths. The shared-layer modules elaborate to the `once` and `twice` programs of the existing
layer-sharing battery `Test/Program/LayerSharingContract.lean`, with the same reference
target, so the placement rule (first use in program order) is checked against programs the
runtime already certifies.

Every pin is a `#guard`: finite evidence that each lift extends the scope by the names its
constructor binds. The universal statement is `Laws/Program/Authoring/Lifts.lean`: every
lift preserves `Src.Scoped` against the one binder table, and `authoring_scoped` discharges
it for the programs below, so a wrong lift fails a proof rather than a program.
-/

set_option autoImplicit false

namespace Test.Program.AuthoringContract

open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Authoring
open Effect4.Api (Val)
open TypeScript (house0)
open TypeScript.Render (expr)

/-! ## Write, then read: the first program of the end-state note -/

/-- `Effect.gen(function* () { const r = yield* Ref.make(0); yield* Ref.set(r, 1); return yield* Ref.get(r) })`,
as an author counts it today. -/
def writeThenReadTree : Api.Program :=
  .bind (.perform .refMake (.lit (.nat 0)))
    (.bind (.perform .refSet (.app "pair" (.cons (.var 0) (.cons (.lit (.nat 1)) .nil))))
      (.perform .refGet (.var 0)))

/-- The same program by name. -/
def writeThenRead : Src NativeOp :=
  bind "r" (Ref.make (nat 0)) <|
  andThen (Ref.set (var "r") (nat 1)) <|
  Ref.get (var "r")

#guard elaborate writeThenRead = .ok writeThenReadTree
#guard (elaborate writeThenRead).toOption.map Api.wellTyped = some true
#guard (elaborate writeThenRead).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 1))
#guard (elaborate writeThenRead).toOption.map (fun e => (Api.print e).map (expr house0 0))
  = some (.ok "Effect.flatMap(Ref.make(0), (a0) => Effect.flatMap(Ref.set(a0, 1), (a1) => Ref.get(a0)))")

/-! ## The same program via `eff` authoring macro -/

/-- `eff { ... }` bracketed sequence with semicolons and implicit trailing expression. -/
def writeThenReadEff : Src NativeOp := eff {
  let r ← Ref.make 0;
  Ref.set r 1;
  Ref.get r
}

#guard elaborate writeThenReadEff = .ok writeThenReadTree
#guard (elaborate writeThenReadEff).toOption.map Api.wellTyped = some true
#guard (elaborate writeThenReadEff).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 1))

/-- `eff do ...` indented sequence with no semicolons. -/
def writeThenReadEffDo : Src NativeOp := eff do
  let r ← Ref.make 0
  Ref.set r 1
  Ref.get r

#guard elaborate writeThenReadEffDo = .ok writeThenReadTree
#guard (elaborate writeThenReadEffDo).toOption.map Api.wellTyped = some true
#guard (elaborate writeThenReadEffDo).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 1))

/-- `eff` block with pure `let :=` binding and `return`. -/
def writeThenReadWithLetAndReturn : Src NativeOp := eff {
  let r ← Ref.make 0;
  let val := 42;
  Ref.set r val;
  return val
}

#guard (elaborate writeThenReadWithLetAndReturn).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 42))

/-- `eff` block with wildcard `_ ←` bindings and unit return. -/
def wildcardBindingProg : Src NativeOp := eff {
  _ ← Ref.make 0;
  let _ ← Ref.make 1;
  return ()
}

#guard elaborate wildcardBindingProg =
  elaborate (andThen (Ref.make (nat 0)) (andThen (Ref.make (nat 1)) (succeed unit)))

/-- `eff` block composing conditionals and nested blocks. -/
def conditionalBranchProg (b : Bool) : Src NativeOp := eff {
  let r ← Ref.make 0;
  if b then eff {
    Ref.set r 1
  } else eff {
    Ref.set r 2
  };
  Ref.get r
}

#guard (elaborate (conditionalBranchProg true)).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 1))
#guard (elaborate (conditionalBranchProg false)).toOption.map (fun e => (Api.runSync e 100).2)
  = some (Exit.success (Val.nat 2))

/-! ## Refusals name the path and the name -/

#guard elaborate (bind "r" (Ref.make (nat 0)) (Ref.get (var "q")) : Src NativeOp)
  = .error ⟨[1], .unbound "q"⟩

#guard elaborate (Ref.get (var "r") : Src NativeOp) = .error ⟨[], .unbound "r"⟩

-- A refusal two binders deep names the deeper path.
#guard elaborate (bind "r" (Ref.make (nat 0)) (bind "s" (Ref.make (nat 1)) (Ref.get (var "t"))) : Src NativeOp)
  = .error ⟨[1, 1], .unbound "t"⟩

/-! ## Shadowing resolves to the nearest binder -/

#guard elaborate (bind "r" (Ref.make (nat 0)) (bind "r" (Ref.make (nat 5)) (Ref.get (var "r"))) : Src NativeOp)
  = .ok (.bind (.perform .refMake (.lit (.nat 0)))
          (.bind (.perform .refMake (.lit (.nat 5))) (.perform .refGet (.var 1))))

-- The outer binder is still reachable under a different name.
#guard elaborate (bind "r" (Ref.make (nat 0)) (bind "s" (Ref.make (nat 5)) (Ref.get (var "r"))) : Src NativeOp)
  = .ok (.bind (.perform .refMake (.lit (.nat 0)))
          (.bind (.perform .refMake (.lit (.nat 5))) (.perform .refGet (.var 0))))

/-! ## Every binding construct, against the level it binds at -/

#guard elaborate (catchCause "c" (fail (str "boom")) (failCause (Cause.fail (var "c"))) : Src NativeOp)
  = .ok (.catchCause (.fail (.lit (.str "boom"))) (.failCause (.fail (.var 0))))

#guard elaborate (matchCause "v" "c" (succeed (nat 1)) (succeed (var "v")) (succeed (var "c")) : Src NativeOp)
  = .ok (.matchCause (.succeed (.lit (.nat 1))) (.succeed (.var 0)) (.succeed (.var 0)))

#guard elaborate (onExit "x" (succeed (nat 1)) (succeed (var "x")) : Src NativeOp)
  = .ok (.onExit (.succeed (.lit (.nat 1))) (.succeed (.var 0)))

#guard elaborate (catchIf "e" (app "eq" [var "e", str "boom"]) (fail (str "boom")) (succeed (var "e")) : Src NativeOp)
  = .ok (.catchIf (.app "eq" (.cons (.var 0) (.cons (.lit (.str "boom")) .nil)))
          (.fail (.lit (.str "boom"))) (.succeed (.var 0)))

#guard elaborate (acquireRelease "a" "x" (Ref.make (nat 0)) (Ref.set (var "a") (nat 9)) : Src NativeOp)
  = .ok (.acquireRelease (.perform .refMake (.lit (.nat 0)))
          (.perform .refSet (.app "pair" (.cons (.var 0) (.cons (.lit (.nat 9)) .nil)))))

#guard elaborate
    (iterate "i" "_" none (nat 0) (app "lt" [var "i", nat 3]) (app "add" [var "i", nat 1])
      (var "i") (Ref.make (var "i")) : Src NativeOp)
  = .ok (.iterate none (.lit (.nat 0))
          (.app "lt" (.cons (.var 0) (.cons (.lit (.nat 3)) .nil)))
          (.app "add" (.cons (.var 0) (.cons (.lit (.nat 1)) .nil)))
          (.var 0)
          (.perform .refMake (.var 0)))

-- The loop's step sees the body's answer at the level after the cursor.
#guard elaborate
    (iterate "i" "a" none (nat 0) (app "lt" [var "i", nat 3]) (var "a") (var "i") (succeed (var "i")) : Src NativeOp)
  = .ok (.iterate none (.lit (.nat 0))
          (.app "lt" (.cons (.var 0) (.cons (.lit (.nat 3)) .nil)))
          (.var 1) (.var 0) (.succeed (.var 0)))

-- `bindWith`: a binder as a Lean function over a fresh name.
#guard elaborate (bindWith (Ref.make (nat 0)) fun r => Ref.get r : Src NativeOp)
  = .ok (.bind (.perform .refMake (.lit (.nat 0))) (.perform .refGet (.var 0)))

-- `selectOptionWith` and `onExitWith`: the same, for the payload of an option and for an exit.
#guard elaborate (selectOptionWith (app "some" [nat 1]) (succeed (nat 0)) fun m => succeed m : Src NativeOp)
  = elaborate (selectOption "m" (app "some" [nat 1]) (succeed (nat 0)) (succeed (var "m")) : Src NativeOp)
#guard elaborate (onExitWith (succeed (nat 1)) fun x => succeed x : Src NativeOp)
  = elaborate (onExit "x" (succeed (nat 1)) (succeed (var "x")) : Src NativeOp)

-- A helper that places its caller's term under a binder. With a written name it captures the
-- caller's variable of that name: the caller's `m` (level 0) reads the payload (level 1).
#guard elaborate (bind "m" (succeed (nat 7))
    (selectOption "m" (app "some" [nat 1]) (succeed (nat 0)) (succeed (var "m"))) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7)))
          (.select (.app "some" (.cons (.lit (.nat 1)) .nil)) .option (.succeed (.lit (.nat 0)))
            (.succeed (.var 1))))
-- With the minted name the caller's `m` keeps its reading, in each of the three forms.
#guard elaborate (bind "m" (succeed (nat 7))
    (selectOptionWith (app "some" [nat 1]) (succeed (nat 0)) fun _ => succeed (var "m")) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7)))
          (.select (.app "some" (.cons (.lit (.nat 1)) .nil)) .option (.succeed (.lit (.nat 0)))
            (.succeed (.var 0))))
#guard elaborate (bind "x" (succeed (nat 7))
    (onExitWith (succeed (nat 1)) fun _ => succeed (var "x")) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7))) (.onExit (.succeed (.lit (.nat 1))) (.succeed (.var 0))))
#guard elaborate (bind "s" (Ref.make (nat 0))
    (Ref.modifyWith (var "s") fun current => app "pair" [var "s", current]) : Src NativeOp)
  = .ok (.bind (.perform .refMake (.lit (.nat 0)))
          (.perform (.refModifyWith (.app "pair" (.cons (.var 0) (.cons (.var 1) .nil)))) (.var 0)))
-- No author can read a minted name: `var` refuses the reserved prefix.
#guard (elaborate (selectOptionWith (app "some" [nat 1]) (succeed (nat 0))
    fun _ => succeed (var (Env.mint {} "payload")) : Src NativeOp)).toOption.isNone

/-! ### The binders of an `eff` block

`let x ← e` binds a Lean variable over a minted name (`bindAs`). So Lean's scoping is the block's:
a term that reads an outer `x` keeps it under an inner `x`. -/

/-- A helper whose block binds `x`, and that places its caller's term under that binder. -/
def addHundred (caller : TermSrc) : Src NativeOp := eff do
  let x ← succeed (nat 100)
  return app "add" [caller, x]

-- The caller's `x` keeps its reading inside the helper: level 0, beside the helper's level 1.
#guard elaborate (eff do
    let x ← succeed (nat 7)
    addHundred x : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7))) (.bind (.succeed (.lit (.nat 100)))
      (.succeed (.app "add" (.cons (.var 0) (.cons (.var 1) .nil))))))
-- Red control: under a written name the caller's `x` reads the helper's binder.
#guard elaborate (bindName "x" (succeed (nat 7)) fun caller =>
    bindName "x" (succeed (nat 100)) fun x => succeed (app "add" [caller, x]) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7))) (.bind (.succeed (.lit (.nat 100)))
      (.succeed (.app "add" (.cons (.var 1) (.cons (.var 1) .nil))))))
-- `var` reads written names alone. A block's variable of the same spelling is another variable: under
-- a written `x` around the block, `var "x"` reads that one, and with none it is refused.
#guard elaborate (bindName "x" (succeed (nat 7)) fun _ => eff do
    let x ← succeed (nat 100)
    return app "add" [x, var "x"] : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7))) (.bind (.succeed (.lit (.nat 100)))
      (.succeed (.app "add" (.cons (.var 1) (.cons (.var 0) .nil))))))
#guard elaborate (eff do
    let x ← succeed (nat 100)
    return app "add" [x, var "x"] : Src NativeOp)
  = .error ⟨[1], .unbound "x"⟩
-- Two stems whose texts meet with the level's digits: `x1` at level 1 and `x` at level 11. Each keeps
-- its own binder, because a mark stands between a stem and its level.
#guard elaborate (bindWith (succeed (nat 0)) fun _ =>
    bindAs "x1" (succeed (nat 7)) fun first =>
      (List.range 9).foldr (fun _ rest => bindWith (succeed (nat 0)) fun _ => rest)
        (bindAs "x" (succeed (nat 100)) fun _ => succeed first) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 0))) (.bind (.succeed (.lit (.nat 7)))
      ((List.range 9).foldr (fun _ rest => .bind (.succeed (.lit (.nat 0))) rest)
        (.bind (.succeed (.lit (.nat 100))) (.succeed (.var 1))))))
-- Two binders of one name in one block: a term built from the first keeps it.
#guard elaborate (eff do
    let x ← succeed (nat 7)
    let outer : TermSrc := x
    let x ← succeed (nat 100)
    return app "add" [outer, x] : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 7))) (.bind (.succeed (.lit (.nat 100)))
      (.succeed (.app "add" (.cons (.var 0) (.cons (.var 1) .nil))))))
-- A layer's body starts at level 0 again and reads nothing around it (`E4-AUTHOR-CE-003`). A term of
-- the outer block is refused there, by its variable's name, although the body binds a variable of
-- the same name at the same level. The mint counts the closed scope, so the two names differ.
#guard elaborate (eff do
    let port ← succeed (nat 1)
    let outer : TermSrc := port
    provideLayer (Layer.effect ⟨⟨10⟩, ⟨4⟩⟩ (eff do
      let port ← succeed (nat 100)
      return app "add" [outer, port])) false (succeed unit) : Src NativeOp)
  = .error ⟨[1, 0, 0, 1], .unbound "port"⟩
-- `bindWith` too: before the count, its outer term read the body's own binder here.
#guard elaborate (bindWith (succeed (nat 1)) fun outer =>
    provideLayer (Layer.effect ⟨⟨10⟩, ⟨4⟩⟩ (bindWith (succeed (nat 100)) fun own =>
      succeed (app "add" [outer, own]))) false (succeed unit) : Src NativeOp)
  = .error ⟨[1, 0, 0, 1], .unbound "_%answer%0%0"⟩

-- `map` through an atom.
#guard elaborate (map "add1" (succeed (nat 1)) : Src NativeOp)
  = .ok (.bind (.succeed (.lit (.nat 1))) (.succeed (.app "add1" (.cons (.var 0) .nil))))

/-! ## A real service, a real layer, shared: the layer-sharing battery's `once` and `twice` by name -/

open Test.Program.LayerSharingContract (kA kRef once twice)

/-- A child started at once, not a daemon, inheriting the mask. -/
def immediateChild : Effect4.Supervision.ForkOptions :=
  { startImmediately := true, daemon := false, maskMode := .inherit }

/-- The counter layer: it takes the `Ref` service, increments it, and provides `kA` as 5. -/
def counter : LayerSrc NativeOp :=
  Layer.effect kA <|
    bind "ref" (service kRef) <|
    andThen (Ref.update "n" (app "succ" [var "n"]) (var "ref")) <|
    succeed (nat 5)

/-- The main program provides the `Ref`, provides `Counter` once and again by reference,
reads the service, then reads the `Ref`. -/
def onceByName : Module NativeOp :=
  { layers := [("Counter", counter)]
    main :=
      bind "r" (Ref.make (nat 0)) <|
      provideService kRef (var "r") <|
      bind "n"
        (provideLayer (Layer.ref "Counter") false <|
          provideLayer (Layer.ref "Counter") false <|
          service kA) <|
      Ref.get (var "r") }

def twiceByName : Module NativeOp :=
  { layers := [("Counter", counter)]
    main :=
      bind "r" (Ref.make (nat 0)) <|
      provideService kRef (var "r") <|
      bind "n"
        (provideLayer (Layer.ref "Counter") false <|
          provideLayer (Layer.ref "Counter") false <|
          provideLayer (Layer.ref "Counter") false <|
          service kA) <|
      Ref.get (var "r") }

-- The first use in program order holds the term; every later use is a reference to that
-- path, which is exactly the battery's `refTarget`.
#guard elaborateModule onceByName = .ok once
#guard elaborateModule twiceByName = .ok twice
#guard (elaborateModule twiceByName).toOption.map Api.wellTyped = some true

/-- A definition whose body names the counter declared at module level (decisions row 341,
step 2): it requires the `Ref` the counter reads. -/
def readCounter : DefSrc NativeOp :=
  { name := "readCounter", params := [], answer := .nat, requires := [kRef],
    body := fun _ => provideLayer (Layer.ref "Counter") false (service kA) }

/-- The main program provides the `Ref` and invokes the definition. -/
def moduleCounter : Module NativeOp :=
  { layers := [("Counter", counter)], defs := [readCounter]
    main :=
      bind "r" (Ref.make (nat 0)) <|
      provideService kRef (var "r") <|
      Def.invoke "readCounter" [] }

-- In a module with definitions the counter is the block's module layer, at `[2, 0]`, and the
-- body's use is a reference to it; the module types and runs to the counter's value.
#guard (elaborateModule moduleCounter).toOption.map (·.refSites []) = some [([0, 0, 0], [2, 0])]
#guard (elaborateModule moduleCounter).toOption.map Api.wellTyped = some true
#guard (elaborateModule moduleCounter).toOption.map (fun p =>
  match (Api.run p 200).exit with
  | some (.success v) => v == .nat 5
  | _ => false) = some true

-- A layer nobody declared refuses at the site that names it.
#guard elaborateModule
    ({ layers := [], main := provideLayer (Layer.ref "Counter") false (service kA) } : Module NativeOp)
  = .error ⟨[0], .unboundLayer "Counter"⟩

-- Two declarations under one name refuse.
#guard elaborateModule
    ({ layers := [("Counter", counter), ("Counter", counter)], main := succeed (nat 0) } : Module NativeOp)
  = .error ⟨[], .duplicateLayer "Counter"⟩

-- A declared layer nobody uses is dropped.
#guard elaborateModule ({ layers := [("Counter", counter)], main := succeed (nat 0) } : Module NativeOp)
  = .ok (.succeed (.lit (.nat 0)))

/-! ## A fork, a scope, and an asynchronous row through `perform` -/

/-- Fork a child that awaits a deferred, complete it, join the child. -/
def rendezvous : Src NativeOp :=
  bind "d" (Authoring.Deferred.make .nat .nat) <|
  bind "f" (withFiber (Action.fork (Authoring.Deferred.await (var "d")) immediateChild)) <|
  andThen (Authoring.Deferred.succeed (var "d") (nat 7)) <|
  awaitFiber (var "f") .joinEffect

#guard (elaborate rendezvous).toOption.map Api.wellTyped = some true

/-! ## The derived forms by name: `Effect.tap` and `Effect.ensuring` are what they print as -/

/-- `Effect.tap(Ref.make(0), (r) => Ref.set(r, 1))`, then `Effect.ensuring` a read. -/
def tapped : Src NativeOp :=
  Forms.ensuring
    (Forms.tapContinuation "r" (Ref.make (nat 0)) (Ref.set (var "r") (nat 1)))
    (succeed (nat 9))

#guard elaborate tapped
  = .ok (.onExit
      (.bind (.perform .refMake (.lit (.nat 0)))
        (.bind (.perform .refSet (.app "pair" (.cons (.var 0) (.cons (.lit (.nat 1)) .nil))))
          (.succeed (.var 0))))
      (.succeed (.lit (.nat 9))))
#guard (elaborate tapped).toOption.map Api.wellTyped = some true
-- The canonical image (`Api.print`) spells the constructors; the forms are what the styled
-- route recognizes them back into (`Codegen/Forms`), and the generated module pins each
-- form's reading against that expansion.
#guard (elaborate tapped).toOption.map (fun e => (Api.print e).map (expr house0 0))
  = some (.ok "Effect.onExit(Effect.flatMap(Ref.make(0), (a0) => Effect.flatMap(Ref.set(a0, 1), (a1) => Effect.succeed(a0))), (a0) => Effect.succeed(9))")

theorem tapped_scoped : Src.Scoped tapped := by
  unfold tapped; authoring_scoped

/-! ## Scope safety by construction: the named programs are scoped, and so are their trees -/

theorem writeThenRead_scoped : Src.Scoped writeThenRead := by
  unfold writeThenRead; authoring_scoped

theorem writeThenReadEff_scoped : Src.Scoped writeThenReadEff := by
  unfold writeThenReadEff; authoring_scoped

theorem writeThenReadEffDo_scoped : Src.Scoped writeThenReadEffDo := by
  unfold writeThenReadEffDo; authoring_scoped

theorem conditionalBranchProg_scoped (b : Bool) : Src.Scoped (conditionalBranchProg b) := by
  cases b <;> unfold conditionalBranchProg <;> authoring_scoped

theorem counter_scoped : LayerSrc.Scoped counter := by
  unfold counter; authoring_scoped

theorem rendezvous_scoped : Src.Scoped rendezvous := by
  unfold rendezvous; authoring_scoped

#guard (elaborate writeThenRead).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborate writeThenReadEff).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborate writeThenReadEffDo).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborate (conditionalBranchProg true)).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborate (conditionalBranchProg false)).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborate rendezvous).toOption.map (Eff.scopedAt 0) = some true
#guard (elaborateModule twiceByName).toOption.map (Eff.scopedAt 0) = some true

/-! ## The generated atom authoring functions (slice ATOMS) -/

-- Reader: a generated function elaborates to the term of `app` at the atom's name
#guard (Atom.eq (nat 1) (nat 2)) {} [] = .ok (.app "eq" (termsOfList [.lit (.nat 1), .lit (.nat 2)]))

-- Finite evaluation: the generated file declares one function for each atom of `NativeAtom.all`
#guard_msgs in
run_meta do
  let env ← Lean.getEnv
  for a in NativeAtom.all do
    let n := `Effect4.Program.Authoring.Atom ++ Lean.Name.mkSimple (NativeAtom.row a).name
    unless env.contains n do Lean.throwError "no generated function {n}"

/-! ## Conditional in an `eff` block (slice IF) -/

-- Reader: a block whose test is a term elaborates to the tree of `ifElse`
#guard elaborate (eff do if (bool true) then succeed (nat 1) else succeed (nat 2) : Src NativeOp)
  = elaborate (ifElse (bool true) (succeed (nat 1)) (succeed (nat 2)) : Src NativeOp)

-- Control: a block whose test is a Boolean of Lean keeps its tree
#guard elaborate (eff do if true then succeed (nat 1) else succeed (nat 2) : Src NativeOp)
  = elaborate (succeed (nat 1) : Src NativeOp)

end Test.Program.AuthoringContract

import Effect4.Data.Constructive
import Effect4.Program.Handler
import Effect4.Api.Session
import Effect4.Laws.Program.ApplicationService
import Effect4.Laws.Program.TypeAlgebra
import Effect4.Laws.Codegen.Services
import Effect4.Laws.Auto.Semantics
import ProofGraph.GoalTag

/-!
# Handler interfaces and their consumers

The placement of each claim follows the handler brief and its proposed decisions row 445.
The design is `docs/research/2026-10-21-handlers/README.md`.
Interface equality compares protocol columns. It states nothing about clause meaning or host progress.
-/

set_option autoImplicit false

namespace Effect4.Program

open Effect4.Api Effect4.Program.Authoring

/-- Concept 7, initial-algebras-folds. Claim handler-fold-root, role fundamental property, R14.
Reach: every operation alphabet and root definition block, including all children.
Consumer: the handlers relation. This states the fold equation, not clause meaning or host behaviour. -/
@[simp, semantics "initial-algebras-folds" (requirement := R14)]
theorem handlersOf_defs {Op : Type} (ds : List DefDecl) (bodies : Effs Op)
    (main : Eff Op) (layers : LayerTerms Op) :
    handlersOf (.defs ds bodies main layers) =
      (servicesOf ds).filterMap (Handler.ofService ds) ++
        (cata_effs handlerAlgebra bodies ++ handlersOf main ++ cata_layers handlerAlgebra layers) := by
  simp only [handlersOf, cata_eff, handlerAlgebra, EffAlgebra.ofLayer,
    List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc]

/-- Helper of handler-fit-protocol: the interface's clause determines its protocol port.
Consumer: ports_of_interface. No clause execution is observed. -/
private def clausePort (c : Clause) : Ty × Program.Row :=
  (.prod (.lit c.1) (requestTy c.2.1),
    (Authoring.Row.host (ServiceSession.replyPrefix ++ c.1)
      (.exitOf c.2.2.1 c.2.2.2) .unit).row)

/-- Helper of handler-fit-protocol: successful interface reading determines all method ports.
Consumer: rows_of_interface. The declaration positions may differ between handlers. -/
private theorem ports_of_interface (decls : List DefDecl) (h : Handler) (cs : List Clause)
    (read : h.interface decls = some cs) :
    h.clauses.mapM (ServiceSession.methodPort decls ⟨h.service, h.init, h.clauses⟩ h.state) =
      .ok (cs.map clausePort) := by
  rcases h with ⟨service, state, init, methods, requires, forwards⟩
  induction methods generalizing cs with
  | nil =>
    change some [] = some cs at read
    cases read
    rfl
  | cons m ms ih =>
    rcases m with ⟨name, position, arity⟩
    simp only [Handler.interface, List.mapM_cons] at read
    obtain ⟨c, hc, rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tail, ht, last⟩ := Option.bind_eq_some_iff.mp rest
    cases last
    obtain ⟨d, hd, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨args, ha, hc⟩ := Option.bind_eq_some_iff.mp hc
    cases hc
    have tailPorts := ih tail ht
    have port : ServiceSession.methodPort decls
        ⟨service, init, (name, position, arity) :: ms⟩ state (name, position, arity) =
        .ok (clausePort (name, args, d.answer, d.error)) := by
      unfold ServiceSession.methodPort Handler.interface
      simp only [List.mapM_cons, List.mapM_nil, hd, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some, ha]
      rfl
    rw [List.mapM_cons, port]
    change (do
      let ps ← ms.mapM (ServiceSession.methodPort decls ⟨service, init, ms⟩ state)
      pure (clausePort (name, args, d.answer, d.error) :: ps)) = _
    rw [tailPorts]
    rfl

/-- Concept 9, host-session-protocol. Claim handler-fit-protocol, role compatibility, R6.
Reach: two handlers of one service with the same successfully read interface.
Consumer: service-session clients. Failed reads do not constitute fit.
This compares protocol rows, not answers, termination or host behaviour. -/
@[semantics "host-session-protocol" (requirement := R6)]
theorem Handler.rows_of_interface (decls decls' : List DefDecl) (h h' : Handler)
    (_sameService : h.service = h'.service) (cs : List Clause)
    (left : h.interface decls = some cs) (right : h'.interface decls' = some cs) :
    ServiceSession.rows decls ⟨h.service, h.init, h.clauses⟩ h.state =
      ServiceSession.rows decls' ⟨h'.service, h'.init, h'.clauses⟩ h'.state := by
  unfold ServiceSession.rows
  rw [ports_of_interface decls h cs left, ports_of_interface decls' h' cs right]

/-- Concept 8, context-requirements. Claim layer-provide-assoc-conditional, role compatibility, R4.
Reach: each key read by the outer layer and supplied by the inner layer remains visible
through the middle layer or remains required by the inner layer. The owner approves this
condition after the brief's condition fails on one key. Consumer: handler layer composition.
This compares layer types. It states no build, sharing or host execution law. -/
@[semantics "context-requirements" (requirement := R4)]
theorem provide_assoc_conditional (a b c : LayerTy)
    (visible : ∀ k, k ∈ a.requires → k ∈ c.out → k ∈ b.out ∨ k ∈ c.requires) :
    LayerTy.provide (LayerTy.provide a b) c = LayerTy.provide a (LayerTy.provide b c) := by
  have requirements :
      Effect4.Row.union
          (Effect4.Row.diff (Effect4.Row.union (Effect4.Row.diff a.requires b.out) b.requires) c.out)
          c.requires =
        Effect4.Row.union (Effect4.Row.diff a.requires b.out)
          (Effect4.Row.union (Effect4.Row.diff b.requires c.out) c.requires) := by
    apply Effect4.Row.eq_of_mem_iff
    intro k
    simp only [Effect4.Row.mem_union, Effect4.Row.mem_diff]
    constructor
    · rintro (⟨ha | hb, hc⟩ | hc)
      · exact .inl ha
      · exact .inr (.inl ⟨hb, hc⟩)
      · exact .inr (.inr hc)
    · rintro (⟨ha, hb⟩ | (⟨hb, hc⟩ | hc))
      · by_cases hc : k ∈ c.out
        · rcases visible k ha hc with hb' | hc'
          · exact (hb hb').elim
          · exact .inr hc'
        · exact .inl ⟨.inl ⟨ha, hb⟩, hc⟩
      · exact .inl ⟨.inr hb, hc⟩
      · exact .inr hc
  unfold LayerTy.provide
  rw [Ty.join_assoc, requirements]

/-! The following helpers serve handler-fit-imposed. They compare declarations only.
Their consumer is Handler.interface_imposed, under concept 9 and requirement R6. -/

/-- Removing the state from a declared request returns exactly its remaining parameters. -/
private theorem methodArgTys_request (ts : List Ty) :
    methodArgTys ts.length (requestTy ts) = some ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases ts with
    | nil => rfl
    | cons u us =>
      change (methodArgTys (u :: us).length (requestTy (u :: us))).map (t :: ·) =
        some (t :: u :: us)
      rw [ih]
      rfl

/-- The state is the first parameter, including a method with no other parameter. -/
private theorem methodArgs_request (state : Ty) (ts : List Ty) (d : DefDecl)
    (request : d.request = requestTy (state :: ts)) :
    methodArgs state d ts.length = some ts := by
  cases ts with
  | nil => simp only [List.length_nil, methodArgs, request, requestTy, ↓reduceIte]
  | cons t ts =>
    simp only [List.length_cons, methodArgs, request, requestTy, ↓reduceIte]
    exact methodArgTys_request (t :: ts)

/-- Mapping a successful traversal keeps the entry paired with its checked type. -/
private theorem methods_as_typed (app : Application NativeOp) (service : String)
    (entries : List (Application.Entry NativeOp)) :
    (entries.mapM fun e => do
      let t ← app.entryTy e
      pure (app.methodDef service e t)) =
      (entries.mapM fun e => do
        let t ← app.entryTy e
        pure (e, t)).map (fun (typed : List (Application.Entry NativeOp × EffTy)) =>
          typed.map fun (e, t) => app.methodDef service e t) := by
  induction entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.mapM_cons]
    rw [ih]
    cases he : app.entryTy e with
    | error why => rfl
    | ok t =>
      cases ht : es.mapM (fun e => do let t ← app.entryTy e; pure (e, t)) <;> rfl

/-- Reading the methods found at consecutive positions reads one clause per element, when each
position holds its element's method. A step of `interface_typed`. -/
private theorem clauses_read {α β γ : Type} (method : Nat → Option β) (read : β → Option γ)
    (clause : α → γ) : ∀ (xs : List α) (k : Nat),
      (∀ i x, xs[i]? = some x → ∃ m, method (k + i) = some m ∧ read m = some (clause x)) →
      ((List.range' k xs.length).filterMap method).mapM read = some (xs.map clause)
  | [], _, _ => rfl
  | x :: xs, k, each => by
    obtain ⟨m, found, answer⟩ := each 0 x rfl
    have later := clauses_read method read clause xs (k + 1) fun i y atY => by
      rw [Nat.add_right_comm]
      exact each (i + 1) y atY
    rw [Nat.add_zero] at found
    rw [List.length_cons, List.range'_succ, List.filterMap_cons, found]
    simp only [List.mapM_cons, answer, later, List.map_cons, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def]

/-- **The interface of a generated service is its typed entries**: one clause per entry, with the
entry's name, its parameters' types and its checked answer and error. Neither the application's
imposed blocks nor its state occur in it. Both laws below read an interface through it. -/
private theorem interface_typed (app : Application NativeOp) (service : String)
    (typed : List (Application.Entry NativeOp × EffTy)) :
    let ds := ((app.contextDef service) ::
      typed.map fun (e, t) => app.methodDef service e t).map DefSrc.decl
    (Handler.ofService ds ⟨service, 0, serviceMethods service ds⟩).bind (Handler.interface ds) =
      some (typed.map fun (e, t) => (e.name, e.params.map (·.2), t.answer, t.error)) := by
  intro ds
  have size : ds.length = typed.length + 1 := by
    simp only [ds, List.map_cons, List.length_cons, List.length_map]
  have methods : serviceMethods service ds =
      (List.range' 1 typed.length).filterMap (methodAt service ds) := by
    unfold serviceMethods
    rw [size, List.range_eq_range', List.range'_succ, List.filterMap_cons]
    rfl
  change (⟨service, app.stateTy, 0, serviceMethods service ds, _, _⟩ : Handler).interface ds = _
  unfold Handler.interface
  rw [methods]
  refine clauses_read _ _ _ typed 1 fun i entry atEntry => ?_
  obtain ⟨e, t⟩ := entry
  have atDecl : ds[1 + i]? = some (app.methodDef service e t).decl := by
    simp only [ds, Nat.add_comm 1 i, List.map_cons, List.getElem?_cons_succ, List.getElem?_map,
      atEntry, Option.map_some]
  refine ⟨(e.name, 1 + i, e.params.length), ?_, ?_⟩
  · simp only [methodAt, atDecl]
    exact ite_eq_left rfl
  · have args := methodArgs_request app.stateTy (e.params.map (·.2)) (app.methodDef service e t).decl
      rfl
    rw [List.length_map] at args
    simp only [atDecl, args, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    rfl

/-- The typed entries that a service's definitions come from. A step of both laws below. -/
private theorem interface_of_serviceDefs {app : Application NativeOp} {service : String}
    {defs : List (DefSrc NativeOp)} (made : app.serviceDefs service = .ok defs) :
    ∃ typed, app.entries.mapM (fun e => do let t ← app.entryTy e; pure (e, t)) = .ok typed ∧
      (Handler.ofService (defs.map DefSrc.decl)
        ⟨service, 0, serviceMethods service (defs.map DefSrc.decl)⟩).bind
          (Handler.interface (defs.map DefSrc.decl)) =
        some (typed.map fun (e, t) => (e.name, e.params.map (·.2), t.answer, t.error)) := by
  unfold Application.serviceDefs at made
  rw [methods_as_typed] at made
  cases found : app.entries.mapM (fun e => do let t ← app.entryTy e; pure (e, t)) with
  | error why => rw [found] at made; cases made
  | ok typed =>
    rw [found] at made
    cases made
    exact ⟨typed, rfl, interface_typed app service typed⟩

/-- Concept 9, host-session-protocol. Claim handler-fit-imposed, role compatibility, R6.
Reach: every application, imposed list and service name, when both serviceDefs constructions succeed.
Consumer: rows_of_interface, hence clients of the service's session protocol.
The handlers come from the generated declarations' init and method roles.
This compares interfaces only. Clause answers, host behaviour and progress remain outside the claim. -/
@[semantics "host-session-protocol" (requirement := R6)]
theorem Handler.interface_imposed (app : Application NativeOp)
    (ms : List (Application.Imposed NativeOp)) (service : String)
    (defs defs' : List (DefSrc NativeOp))
    (left : app.serviceDefs service = .ok defs)
    (right : (Application.serviceDefs { app with imposed := ms } service) = .ok defs') :
    let ds := defs.map DefSrc.decl
    let ds' := defs'.map DefSrc.decl
    ((Handler.ofService ds ⟨service, 0, serviceMethods service ds⟩).bind
      (Handler.interface ds)) =
    ((Handler.ofService ds' ⟨service, 0, serviceMethods service ds'⟩).bind
      (Handler.interface ds')) := by
  obtain ⟨typed, found, first⟩ := interface_of_serviceDefs left
  obtain ⟨typed', found', second⟩ := interface_of_serviceDefs right
  have same : typed = typed' := Except.ok.inj (found.symm.trans found')
  dsimp only
  rw [first, second, same]

/-- Concept 8, context-requirements. Claim layer-provide-tensor-interchange, role compatibility, R4.
Reach: each upper layer requires only keys provided by its own lower layer.
Consumer: composition of handler layer types. This states no build or host execution law.
The side conditions exclude requirements supplied only by the other lower layer. -/
@[semantics "context-requirements" (requirement := R4)]
theorem provide_tensor_interchange (a b c d : LayerTy)
    (left : Effect4.Row.Subset a.requires c.out)
    (right : Effect4.Row.Subset b.requires d.out) :
    LayerTy.provide (LayerTy.merge a b) (LayerTy.merge c d) =
      LayerTy.merge (LayerTy.provide a c) (LayerTy.provide b d) := by
  have combined : Effect4.Row.Subset (Effect4.Row.union a.requires b.requires)
      (Effect4.Row.union c.out d.out) := by
    intro k hk
    rcases (Effect4.Row.mem_union k _ _).mp hk with ha | hb
    · exact (Effect4.Row.mem_union k _ _).mpr (.inl (left k ha))
    · exact (Effect4.Row.mem_union k _ _).mpr (.inr (right k hb))
  have dl := (Effect4.Row.diff_eq_empty_iff_subset _ _).mpr left
  have dr := (Effect4.Row.diff_eq_empty_iff_subset _ _).mpr right
  have dc := (Effect4.Row.diff_eq_empty_iff_subset _ _).mpr combined
  have errors : (a.error.join b.error).join (c.error.join d.error) =
      (a.error.join c.error).join (b.error.join d.error) := by
    rw [Ty.join_assoc a.error, ← Ty.join_assoc b.error,
      Ty.join_comm b.error c.error, Ty.join_assoc c.error, ← Ty.join_assoc a.error]
  unfold LayerTy.provide LayerTy.merge
  rw [dl, dr, dc, Effect4.Row.union_empty_left, Effect4.Row.union_empty_left,
    Effect4.Row.union_empty_left, errors]

/-- An entry's type reads the application's declarations and nothing else of it. -/
private theorem entryTy_declarations {a b : Application NativeOp}
    (declarations : a.declarations = b.declarations) (e : Application.Entry NativeOp) :
    a.entryTy e = b.entryTy e :=
  congrArg (fun d : Module NativeOp => Application.entryTy
    { name := "", rows := d.rows, services := d.services, layers := d.layers, defs := d.defs,
      types := d.types, entries := [] } e) declarations

/-- **Joining two applications joins their interfaces**, whatever blocks wrap the first.
Concept 9, host-session-protocol. Claim imposed-wrap-tensor, role compatibility, R6.
Reach: the applications share their declarations, and all three serviceDefs constructions succeed.
The combined service has the first entries, then the second's. Its interface is the two
interfaces in that order, since an interface is its typed entries (`interface_typed`). Entry names
need not be disjoint, and a wrapper may name any entry.
Consumer: handler interface composition. The owner chooses interface equality after removing state.
This states no equality of clause behaviour, state translation, build or host execution. -/
@[semantics "host-session-protocol" (requirement := R6)]
theorem wrap_tensor (a b : Application NativeOp) (ms : List (Application.Imposed NativeOp))
    (service : String) (combined left right : List (DefSrc NativeOp))
    (declarations : a.declarations = b.declarations)
    (hc : Application.serviceDefs { a with entries := a.entries ++ b.entries, imposed := ms }
      service = .ok combined)
    (hl : Application.serviceDefs { a with imposed := ms } service = .ok left)
    (hr : b.serviceDefs service = .ok right) :
    let read := fun (defs : List (DefSrc NativeOp)) =>
      let ds := defs.map DefSrc.decl
      (Handler.ofService ds ⟨service, 0, serviceMethods service ds⟩).bind (Handler.interface ds)
    read combined = (do
      let cs ← read left
      let cs' ← read right
      pure (cs ++ cs')) := by
  obtain ⟨typed, found, first⟩ := interface_of_serviceDefs hl
  obtain ⟨typed', found', second⟩ := interface_of_serviceDefs hr
  obtain ⟨joined, foundJoined, both⟩ := interface_of_serviceDefs hc
  simp only [← entryTy_declarations declarations] at found'
  have split : joined = typed ++ typed' := by
    have atLeft := Constructive.List.mapM_ok_iff.mp found
    have atRight := Constructive.List.mapM_ok_iff.mp found'
    refine Except.ok.inj (foundJoined.symm.trans (Constructive.List.mapM_ok_iff.mpr ?_))
    rw [List.map_append, List.map_append]
    exact (congrArg (· ++ _) atLeft).trans (congrArg (_ ++ ·) atRight)
  dsimp only
  rw [first, second, both, split, List.map_append]
  rfl

end Effect4.Program

module

public import Effect4.Store.Domain.NodeRead
public import Effect4.Store.Domain.Transaction
public import Effect4.Store.Domain.Action
meta import Effect4.Store.Carrier.Kind
meta import Effect4.Store.Domain.Node
meta import Effect4.Store.Domain.Transaction

/-!
# Store.Store

Owner: the heterogeneous node store, admission, the three put outcomes, the typed `put`
face over `Content`, closure as a theorem, and the roots plane.

The store is a list of nodes keyed by digest and a list of roots (Q3): ids are gone, names live
in the roots plane, and a node is found by its digest (`find`, the first binding). Admission
(`putNode`) refuses, in this order, a payload some frame of which is `2^64` bytes or longer
(`oversize`: the length prefix would lie), a version byte other than `0` (`badVersion`), a `ref`
frame with an unregistered kind byte or a wrong length (`malformedRef`), a handle in a content
node (`handleInContent`, M2), then an edge that names no node (`dangling`) or a node of another kind (`wrongKind`). The spec edge is exempt exactly
for the genesis — kind `schema` with the zero spec — and for nothing else (Q6), so a zero spec
anywhere else is `dangling zeroDigest`. Then the result rule (`resultFault`, seams ST3): a result
node must read as the common envelope (`badEnvelope`, `Node.resultQuery?`), and no binding may
answer its query with another node (`poisoned`, naming the query and both results). A resident
address waives no check. After admission the address is `sha256 (Node.encode n)`
and the outcome is `fresh` (appended), `duplicate` (the resident is `n`; nothing changes), or
`conflict occupant` (the resident differs: an exhibited collision, surfaced and never
overwritten — the store is grow-only).

`Closed` says every resident node's checked edges resolve at their kinds. It is a theorem about
stores, not a subtype: `empty_closed`, and `putNode_closed` for every outcome. `Sound` is the
full invariant a store built by `putNode` keeps — every resident node is version `0`, has a
well-formed payload, no malformed reference, and no handle in content. Each node sits at its own
address, and the store is `Closed`. Every binding passes the result rule among all bindings
(`ResultOnce`), so no two distinct results answer one query (`cas-result-once`). `Store.verify` re-establishes these properties from bytes.
`putNode_ok` retains the existing admission and outcome conclusions. `putNode_ok_handleFree`
establishes M2 for every successful insertion.

The typed `put` applies `putNode` to `nodeOf`, with its digest typed as `Ref α`.
`Cas.get` owns typed reading in `src/Effect4/Store/Domain/Cas.lean`.
It checks version, kind, spec, and canonical payload before returning a value.
`put_conflict` identifies an occupied address with a different node.
`put_duplicate` requires the resident node's admission premises because admission precedes lookup.
Roots hold fixed policies, target kinds, and complete heads.
`Store.move` in `src/Effect4/Store/Domain/Cas.lean` owns their checked transitions.
-/

@[expose] public section

set_option autoImplicit false

namespace Effect4.Store

open Effect4 (Document)

/-! ## Roots and the store -/

/-- The store: nodes keyed by digest, in insertion order, and the roots. -/
structure Store where
  nodes : List (Digest × Node)
  roots : List Root
deriving Repr

/-- The empty store. -/
def Store.empty : Store := ⟨[], []⟩

/-- The first node filed under a digest. -/
def findIn : List (Digest × Node) → Digest → Option Node
  | [], _ => none
  | (d', n) :: rest, d => if d' = d then some n else findIn rest d

/-- The node at a digest, if any. -/
def Store.find (s : Store) (d : Digest) : Option Node := findIn s.nodes d

/-- Resident node identity for `cas-resident-injective` (R13, decisions row 411 (1)).
Both nodes reside at their own addresses in the same store. No hash injectivity premise is needed.
`Test/Store/NodeContract.lean` consumes this law before the transaction slices. -/
theorem address_inj_resident {s : Store} {n m : Node}
    (hn : s.find (sha256 n.encode) = some n)
    (hm : s.find (sha256 m.encode) = some m)
    (he : sha256 n.encode = sha256 m.encode) : n = m := by
  rw [he] at hn
  exact Option.some.inj (hn.symm.trans hm)

/-- The untyped read. -/
def Store.getNode (s : Store) (d : Digest) : Option Node := s.find d

theorem findIn_append_some {l₁ l₂ : List (Digest × Node)} {d : Digest} {n : Node}
    (h : findIn l₁ d = some n) : findIn (l₁ ++ l₂) d = some n := by
  induction l₁ with
  | nil => exact nomatch h
  | cons p rest ih =>
    obtain ⟨d', m⟩ := p
    by_cases hd : d' = d
    · simp only [findIn, List.cons_append, ite_eq_left hd] at h ⊢
      exact h
    · simp only [findIn, List.cons_append, ite_eq_right hd] at h ⊢
      exact ih h

theorem findIn_append_none {l₁ l₂ : List (Digest × Node)} {d : Digest}
    (h : findIn l₁ d = none) : findIn (l₁ ++ l₂) d = findIn l₂ d := by
  induction l₁ with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨d', m⟩ := p
    by_cases hd : d' = d
    · simp only [findIn, ite_eq_left hd] at h
      exact nomatch h
    · simp only [findIn, List.cons_append, ite_eq_right hd] at h ⊢
      exact ih h

/-- What is found is a binding of the list. -/
theorem findIn_mem {l : List (Digest × Node)} {d : Digest} {n : Node} (h : findIn l d = some n) :
    (d, n) ∈ l := by
  induction l with
  | nil => exact nomatch h
  | cons p rest ih =>
    obtain ⟨d', m⟩ := p
    by_cases hd : d' = d
    · simp only [findIn, ite_eq_left hd] at h
      injection h with h
      subst hd h
      exact List.Mem.head _
    · simp only [findIn, ite_eq_right hd] at h
      exact List.Mem.tail _ (ih h)

/-- A find in a list with one binding appended: the old answer, or the new binding when the old
answer was nothing. -/
theorem findIn_append_single {l : List (Digest × Node)} {d d' : Digest} {n m : Node}
    (h : findIn (l ++ [(d, n)]) d' = some m) :
    findIn l d' = some m ∨ (findIn l d' = none ∧ d' = d ∧ m = n) := by
  cases hl : findIn l d' with
  | some k =>
    rw [findIn_append_some hl] at h
    injection h with h
    exact Or.inl (by rw [h])
  | none =>
    rw [findIn_append_none hl] at h
    simp only [findIn] at h
    split at h
    · next hd =>
      injection h with h
      exact Or.inr ⟨rfl, hd.symm, h.symm⟩
    · exact nomatch h

/-! ## Admission -/

/-- Why a put or a root move is refused. -/
inductive Admission where
  /-- An edge names no node. -/
  | dangling (missing : Digest)
  /-- An edge names a node of another kind. -/
  | wrongKind (ref : Digest) (expected actual : Kind)
  /-- A `ref` frame with an unregistered kind byte or a digest that is not thirty-two bytes. -/
  | malformedRef
  /-- A content node contains a run handle (M2). -/
  | handleInContent
  /-- A node header does not contain all thirty-two spec bytes. -/
  | shortSpec
  /-- A node's kind byte is not registered. -/
  | unregisteredKind (found : UInt8)
  /-- A payload frame is malformed. -/
  | badFrame
  /-- Bytes follow the one complete payload value. -/
  | trailing
  /-- A payload frame uses an unregistered tag. -/
  | unknownTag (found : UInt8)
  /-- Some frame's payload is `2^64` bytes or longer: the length prefix would lie. -/
  | oversize
  /-- A version byte other than `0`. -/
  | badVersion
  /-- A word's binding whose address holds a different node: an exhibited collision, surfaced by
  `Word.apply`, never overwritten. -/
  | conflict (address : Digest) (occupant : Node)
  /-- A result node whose payload does not read as the common envelope (`Node.resultQuery?`). -/
  | badEnvelope
  /-- A second distinct result for one query: the query, the resident result and the refused one. -/
  | poisoned (query first second : Digest)
deriving DecidableEq, Repr

/-- Preserve byte-reading refusals before semantic node admission. -/
def Admission.ofRead : Node.ReadRefusal → Admission
  | .shortSpec => .shortSpec
  | .badVersion _ => .badVersion
  | .unregisteredKind found => .unregisteredKind found
  | .badFrame => .badFrame
  | .trailing => .trailing
  | .unknownTag found => .unknownTag found

/-- What a put did. -/
inductive Outcome where
  /-- The node was appended. -/
  | fresh
  /-- The node was already resident at its address; nothing changed. -/
  | duplicate
  /-- Another node is resident at the address; nothing changed, and the occupant is exhibited. -/
  | conflict (occupant : Node)
deriving DecidableEq, Repr

/-- An edge resolves: its digest is filed, at its kind. -/
def Store.Resolves (s : Store) (e : AnyRef) : Prop :=
  ∃ m, s.find e.digest = some m ∧ m.kind = e.kind

/-- One edge, checked. -/
def Store.checkEdge (s : Store) (e : AnyRef) : Except Admission Unit :=
  match s.find e.digest with
  | some m => if m.kind = e.kind then .ok () else .error (.wrongKind e.digest e.kind m.kind)
  | none => .error (.dangling e.digest)

/-- Edges checked in order; the first refusal is the answer. -/
def Store.checkAll (s : Store) : List AnyRef → Except Admission Unit
  | [] => .ok ()
  | e :: es =>
    match s.checkEdge e with
    | .ok () => s.checkAll es
    | .error a => .error a

/-- Every checked edge of a node resolves at its kind; the genesis's spec edge is exempt
(`Node.checkedEdges`). -/
def Store.checkEdges (s : Store) (n : Node) : Except Admission Unit := s.checkAll n.checkedEdges

theorem checkEdge_ok_iff (s : Store) (e : AnyRef) : s.checkEdge e = .ok () ↔ s.Resolves e := by
  unfold Store.checkEdge Store.Resolves
  constructor
  · intro h
    split at h
    · next m hm =>
      split at h
      · next hk => exact ⟨m, hm, hk⟩
      · exact nomatch h
    · exact nomatch h
  · intro ⟨m, hm, hk⟩
    simp only [hm, ite_eq_left hk]

theorem checkAll_ok_iff (s : Store) :
    ∀ es : List AnyRef, s.checkAll es = .ok () ↔ ∀ e ∈ es, s.Resolves e
  | [] => by simp [Store.checkAll]
  | e :: es => by
    constructor
    · intro h
      simp only [Store.checkAll] at h
      split at h
      · next hce =>
        intro e' he'
        rcases List.mem_cons.mp he' with rfl | he'
        · exact (checkEdge_ok_iff s e').mp hce
        · exact ((checkAll_ok_iff s es).mp h) e' he'
      · exact nomatch h
    · intro h
      simp only [Store.checkAll, (checkEdge_ok_iff s e).mpr (h e (List.Mem.head _))]
      exact (checkAll_ok_iff s es).mpr fun e' he' => h e' (List.Mem.tail _ he')

theorem checkEdges_ok_iff (s : Store) (n : Node) :
    s.checkEdges n = .ok () ↔ ∀ e ∈ n.checkedEdges, s.Resolves e :=
  checkAll_ok_iff s n.checkedEdges

/-! ## Closure and growth -/

/-- Every resident node's checked edges resolve at their kinds. -/
def Closed (s : Store) : Prop :=
  ∀ d n, s.find d = some n → ∀ e ∈ n.checkedEdges, s.Resolves e

theorem empty_closed : Closed Store.empty := fun _ _ h => nomatch h

/-- Every node of `a` is a node of `b`, at the same digest. -/
def Store.sub (a b : Store) : Prop := ∀ d n, a.find d = some n → b.find d = some n

theorem Store.sub_refl (s : Store) : s.sub s := fun _ _ h => h

theorem Store.sub_trans {a b c : Store} (h₁ : a.sub b) (h₂ : b.sub c) : a.sub c :=
  fun d n h => h₂ d n (h₁ d n h)

/-- Resolution survives growth. -/
theorem resolves_mono {a b : Store} (h : a.sub b) {e : AnyRef} (hr : a.Resolves e) : b.Resolves e :=
  let ⟨m, hm, hk⟩ := hr
  ⟨m, h _ _ hm, hk⟩

/-! ## Results: one per query -/

/-- The first binding that answers `query` with a node other than `node`. It scans every binding,
shadowed ones included, and compares nodes, never addresses. -/
def resultConflict : List (Digest × Node) → Digest → Node → Option (Digest × Node)
  | [], _, _ => none
  | (digest, other) :: rest, query, node =>
    match other.resultQuery? with
    | some found =>
      if found = query then
        if other = node then resultConflict rest query node else some (digest, other)
      else resultConflict rest query node
    | none => resultConflict rest query node

/-- No conflicting binding means that every binding answering the query is the node itself.
Helper of `cas-result-once`. -/
theorem resultConflict_none_iff (nodes : List (Digest × Node)) (query : Digest) (node : Node) :
    resultConflict nodes query node = none ↔
      ∀ binding ∈ nodes, binding.2.resultQuery? = some query → binding.2 = node := by
  induction nodes with
  | nil => exact ⟨(fun _ _ member => nomatch member), fun _ => rfl⟩
  | cons binding rest ih =>
    obtain ⟨digest, other⟩ := binding
    simp only [resultConflict]
    cases answers : other.resultQuery? with
    | none =>
      simp only
      rw [ih]
      constructor
      · intro all b member same
        rcases List.mem_cons.mp member with rfl | member
        · rw [answers] at same
          exact nomatch same
        · exact all b member same
      · intro all b member same
        exact all b (List.mem_cons_of_mem _ member) same
    | some found =>
      simp only
      by_cases sameQuery : found = query
      · rw [ite_eq_left sameQuery]
        by_cases sameNode : other = node
        · rw [ite_eq_left sameNode, ih]
          constructor
          · intro all b member same
            rcases List.mem_cons.mp member with rfl | member
            · exact sameNode
            · exact all b member same
          · intro all b member same
            exact all b (List.mem_cons_of_mem _ member) same
        · rw [ite_eq_right sameNode]
          constructor
          · intro h
            exact nomatch h
          · intro all
            exact absurd (all (digest, other) List.mem_cons_self (by rw [answers, sameQuery]))
              sameNode
      · rw [ite_eq_right sameQuery, ih]
        constructor
        · intro all b member same
          rcases List.mem_cons.mp member with rfl | member
          · rw [answers] at same
            exact absurd (Option.some.inj same) sameQuery
          · exact all b member same
        · intro all b member same
          exact all b (List.mem_cons_of_mem _ member) same

/-- A conflict names a binding of the list that answers the query with another node. -/
theorem resultConflict_some {nodes : List (Digest × Node)} {query : Digest} {node : Node}
    {found : Digest × Node} (h : resultConflict nodes query node = some found) :
    found ∈ nodes ∧ found.2.resultQuery? = some query ∧ found.2 ≠ node := by
  induction nodes with
  | nil => exact nomatch h
  | cons binding rest ih =>
    obtain ⟨digest, other⟩ := binding
    simp only [resultConflict] at h
    split at h
    · next answer answers =>
      split at h
      · next sameQuery =>
        split at h
        · obtain ⟨member, same, differ⟩ := ih h
          exact ⟨List.mem_cons_of_mem _ member, same, differ⟩
        · next differ =>
          injection h with h
          subst h
          exact ⟨List.mem_cons_self, by rw [answers, sameQuery], differ⟩
      · obtain ⟨member, same, differ⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ member, same, differ⟩
    · obtain ⟨member, same, differ⟩ := ih h
      exact ⟨List.mem_cons_of_mem _ member, same, differ⟩

/-- Fewer bindings find no new conflict. Helper of `cas-result-once`, for closures and words. -/
theorem resultConflict_none_subset {small large : List (Digest × Node)} {query : Digest} {node : Node}
    (subset : ∀ binding ∈ small, binding ∈ large) (absent : resultConflict large query node = none) :
    resultConflict small query node = none :=
  (resultConflict_none_iff small query node).mpr fun binding member same =>
    (resultConflict_none_iff large query node).mp absent binding (subset binding member) same

/-- Why a node fails the result rule: it does not read as the envelope, or a binding answers its
query with another node. -/
inductive ResultFault where
  | badEnvelope
  | poisoned (query first : Digest)
deriving DecidableEq, Repr

/-- The result rule among `nodes`, the one operation every node entrance applies: insertion
(`Store.putNode`), word admission (`Binding.admissibleAfter`) and verification
(`Store.verifyNode`). A node that is not a result passes. -/
def resultFault (nodes : List (Digest × Node)) (n : Node) : Option ResultFault :=
  if n.kind = .result then
    match n.resultQuery? with
    | none => some .badEnvelope
    | some query =>
      match resultConflict nodes query n with
      | some (first, _) => some (.poisoned query first)
      | none => none
  else none

/-- A node passes the result rule among `nodes`: a result reads as the envelope, and every binding
answering its query is the node itself. -/
def ResultOnce (nodes : List (Digest × Node)) (n : Node) : Prop :=
  n.kind = .result → ∃ query, n.resultQuery? = some query ∧ resultConflict nodes query n = none

theorem resultFault_none_iff (nodes : List (Digest × Node)) (n : Node) :
    resultFault nodes n = none ↔ ResultOnce nodes n := by
  unfold resultFault ResultOnce
  by_cases result : n.kind = .result
  · rw [ite_eq_left result]
    constructor
    · intro h _
      split at h
      · exact nomatch h
      · next query answers =>
        split at h
        · exact nomatch h
        · next absent => exact ⟨query, answers, absent⟩
    · intro h
      obtain ⟨query, answers, absent⟩ := h result
      rw [answers]
      simp only [absent]
  · rw [ite_eq_right result]
    exact ⟨fun _ isResult => absurd isResult result, fun _ => rfl⟩

/-- A node that is not a result passes the result rule anywhere. -/
theorem resultOnce_of_not_result {nodes : List (Digest × Node)} {n : Node} (h : n.kind ≠ .result) :
    ResultOnce nodes n :=
  fun isResult => absurd isResult h

/-- The rule survives fewer bindings. Helper of `cas-result-once`, for closures. -/
theorem resultOnce_subset {small large : List (Digest × Node)} {n : Node}
    (subset : ∀ binding ∈ small, binding ∈ large) (h : ResultOnce large n) : ResultOnce small n :=
  fun isResult =>
    let ⟨query, answers, absent⟩ := h isResult
    ⟨query, answers, resultConflict_none_subset subset absent⟩

/-- The rule survives more bindings that answer the node's query only with the node itself. -/
theorem resultOnce_append_of {nodes extra : List (Digest × Node)} {n : Node} (h : ResultOnce nodes n)
    (same : ∀ g ∈ extra, ∀ query, n.resultQuery? = some query → g.2.resultQuery? = some query →
      g.2 = n) :
    ResultOnce (nodes ++ extra) n := fun isResult =>
  let ⟨query, answers, absent⟩ := h isResult
  ⟨query, answers, (resultConflict_none_iff _ query n).mpr fun c member qc =>
    (List.mem_append.mp member).elim
      (fun inNodes => (resultConflict_none_iff nodes query n).mp absent c inNodes qc)
      (fun inExtra => same c inExtra query answers qc)⟩

/-- Every binding passes the result rule among all bindings. -/
def ResultsOnce (nodes : List (Digest × Node)) : Prop := ∀ binding ∈ nodes, ResultOnce nodes binding.2

/-- Under the rule, two bindings that answer one query hold one node: `result_once`'s step. -/
theorem ResultsOnce.unique {nodes : List (Digest × Node)} (h : ResultsOnce nodes)
    {a b : Digest × Node} (ha : a ∈ nodes) (hb : b ∈ nodes) {query : Digest}
    (qa : a.2.resultQuery? = some query) (qb : b.2.resultQuery? = some query) : a.2 = b.2 := by
  obtain ⟨query', answers, absent⟩ := h a ha (Node.resultQuery?_kind qa)
  rw [qa] at answers
  injection answers with same
  subst same
  exact ((resultConflict_none_iff nodes query a.2).mp absent b hb qb).symm

/-- Appending a node that passed the rule keeps every binding passing it. Helper of
`cas-result-once`, consumed by `putNode_sound` and the word laws. -/
theorem resultsOnce_append {nodes : List (Digest × Node)} {d : Digest} {n : Node}
    (old : ResultsOnce nodes) (new : ResultOnce nodes n) : ResultsOnce (nodes ++ [(d, n)]) := by
  have toNew : ∀ c ∈ nodes, ∀ query, n.resultQuery? = some query →
      c.2.resultQuery? = some query → c.2 = n := by
    intro c member query answers same
    obtain ⟨query', answers', absent⟩ := new (Node.resultQuery?_kind answers)
    rw [answers] at answers'
    injection answers' with q
    subst q
    exact (resultConflict_none_iff nodes query n).mp absent c member same
  intro b member isResult
  rcases List.mem_append.mp member with member | member
  · obtain ⟨query, answers, absent⟩ := old b member isResult
    refine ⟨query, answers, (resultConflict_none_iff _ query b.2).mpr ?_⟩
    intro c memberC same
    rcases List.mem_append.mp memberC with memberC | memberC
    · exact (resultConflict_none_iff nodes query b.2).mp absent c memberC same
    · rw [List.mem_singleton] at memberC
      subst memberC
      exact (toNew b member query same answers).symm
  · rw [List.mem_singleton] at member
    subst member
    obtain ⟨query, answers, absent⟩ := new isResult
    refine ⟨query, answers, (resultConflict_none_iff _ query n).mpr ?_⟩
    intro c memberC same
    rcases List.mem_append.mp memberC with memberC | memberC
    · exact (resultConflict_none_iff nodes query n).mp absent c memberC same
    · rw [List.mem_singleton] at memberC
      subst memberC
      rfl

/-! ## The put -/

/-- Admission, then the address, then the outcome. -/
def Store.putNode (s : Store) (n : Node) : Except Admission (Outcome × Digest × Store) :=
  if n.payload.WF then
    if n.version = 0 then
      if n.malformedRef then .error .malformedRef
      else if n.handleInContent then .error .handleInContent
      else
        match s.checkEdges n with
        | .error a => .error a
        | .ok () =>
          match resultFault s.nodes n with
          | some .badEnvelope => .error .badEnvelope
          | some (.poisoned query first) => .error (.poisoned query first (sha256 n.encode))
          | none =>
            match s.find (sha256 n.encode) with
            | some m =>
              if m = n then .ok (.duplicate, sha256 n.encode, s)
              else .ok (.conflict m, sha256 n.encode, s)
            | none => .ok (.fresh, sha256 n.encode, { s with nodes := s.nodes ++ [(sha256 n.encode, n)] })
    else .error .badVersion
  else .error .oversize

theorem bool_eq_false_of_not {b : Bool} (h : ¬ b = true) : b = false := by
  cases b
  · rfl
  · exact absurd rfl h

/-- M2 acceptance implies the existing admission and outcome conclusions.
Helper for `putNode_ok`. -/
theorem putNode_accepted_new_to_old {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) :
    n.payload.WF ∧ n.version = 0 ∧ n.malformedRef = false ∧
      (∀ e ∈ n.checkedEdges, s.Resolves e) ∧ d = sha256 n.encode ∧
      ((o = .fresh ∧ s.find d = none ∧ s' = { s with nodes := s.nodes ++ [(d, n)] }) ∨
       (o = .duplicate ∧ s.find d = some n ∧ s' = s) ∨
       (∃ m, o = .conflict m ∧ s.find d = some m ∧ m ≠ n ∧ s' = s)) := by
  unfold Store.putNode at h
  split at h
  · next hwf =>
    split at h
    · next hv =>
      split at h
      · exact nomatch h
      · next hm =>
        split at h
        · exact nomatch h
        · next hm2 =>
          split at h
          · exact nomatch h
          · next hce =>
            have hres := (checkEdges_ok_iff s n).mp hce
            have hm' := bool_eq_false_of_not hm
            split at h
            · exact nomatch h
            · exact nomatch h
            · split at h
              · next m hfind =>
                split at h
                · next heq =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨ho, hd, hs⟩ := h
                  subst heq
                  refine ⟨hwf, hv, hm', hres, hd.symm, Or.inr (Or.inl ⟨ho.symm, ?_, hs.symm⟩)⟩
                  rw [← hd]
                  exact hfind
                · next hne =>
                  simp only [Except.ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨ho, hd, hs⟩ := h
                  refine ⟨hwf, hv, hm', hres, hd.symm, Or.inr (Or.inr ⟨m, ho.symm, ?_, hne, hs.symm⟩)⟩
                  rw [← hd]
                  exact hfind
              · next hfind =>
                simp only [Except.ok.injEq, Prod.mk.injEq] at h
                obtain ⟨ho, hd, hs⟩ := h
                refine ⟨hwf, hv, hm', hres, hd.symm, Or.inl ⟨ho.symm, ?_, ?_⟩⟩
                · rw [← hd]
                  exact hfind
                · rw [← hs, hd]
    · exact nomatch h
  · exact nomatch h

/-- The existing admission and outcome conclusions of a successful put.
The M2 conclusion is `putNode_ok_handleFree`; the result rule's is `putNode_ok_result`. -/
theorem putNode_ok {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) :
    n.payload.WF ∧ n.version = 0 ∧ n.malformedRef = false ∧
      (∀ e ∈ n.checkedEdges, s.Resolves e) ∧ d = sha256 n.encode ∧
      ((o = .fresh ∧ s.find d = none ∧ s' = { s with nodes := s.nodes ++ [(d, n)] }) ∨
       (o = .duplicate ∧ s.find d = some n ∧ s' = s) ∨
       (∃ m, o = .conflict m ∧ s.find d = some m ∧ m ≠ n ∧ s' = s)) :=
  putNode_accepted_new_to_old h

/-- Every accepted node passes M2 before edge or resident checks.
Placement: exact-codecs, stored node admission, preservation, R13.
Consumers: `putNode_sound`, word admission, and replay. -/
theorem putNode_ok_handleFree {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) : n.handleInContent = false := by
  unfold Store.putNode at h
  split at h
  · split at h
    · split at h
      · exact nomatch h
      · split at h
        · exact nomatch h
        · next hm2 => exact bool_eq_false_of_not hm2
    · exact nomatch h
  · exact nomatch h

/-- Every accepted node passes the result rule among the store's bindings (seams ST3).
Helper of `cas-result-once`: consumed by `putNode_sound` and the word laws. -/
theorem putNode_ok_result {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) : ResultOnce s.nodes n := by
  unfold Store.putNode at h
  split at h
  · split at h
    · split at h
      · exact nomatch h
      · split at h
        · exact nomatch h
        · split at h
          · exact nomatch h
          · split at h
            · exact nomatch h
            · exact nomatch h
            · next passes => exact (resultFault_none_iff s.nodes n).mp passes
    · exact nomatch h
  · exact nomatch h

/-- The put of an admissible node whose address is free: `fresh`, appended. -/
theorem putNode_fresh {s : Store} {n : Node} (hwf : n.payload.WF) (hv : n.version = 0)
    (hm : n.malformedRef = false) (hm2 : n.handleInContent = false)
    (he : ∀ e ∈ n.checkedEdges, s.Resolves e) (hr : ResultOnce s.nodes n)
    (hf : s.find (sha256 n.encode) = none) :
    s.putNode n = .ok (.fresh, sha256 n.encode, { s with nodes := s.nodes ++ [(sha256 n.encode, n)] }) := by
  unfold Store.putNode
  rw [ite_eq_left hwf, ite_eq_left hv, hm, ite_eq_right Bool.false_ne_true, hm2,
    ite_eq_right Bool.false_ne_true, (checkEdges_ok_iff s n).mpr he, (resultFault_none_iff s.nodes n).mpr hr]
  simp only [hf]

/-- The put of an admissible node already resident at its address: `duplicate`, unchanged. -/
theorem putNode_duplicate {s : Store} {n : Node} (hwf : n.payload.WF) (hv : n.version = 0)
    (hm : n.malformedRef = false) (hm2 : n.handleInContent = false)
    (he : ∀ e ∈ n.checkedEdges, s.Resolves e) (hr : ResultOnce s.nodes n)
    (hf : s.find (sha256 n.encode) = some n) :
    s.putNode n = .ok (.duplicate, sha256 n.encode, s) := by
  unfold Store.putNode
  rw [ite_eq_left hwf, ite_eq_left hv, hm, ite_eq_right Bool.false_ne_true, hm2,
    ite_eq_right Bool.false_ne_true, (checkEdges_ok_iff s n).mpr he, (resultFault_none_iff s.nodes n).mpr hr]
  simp only [hf, ite_true]

/-- A put never removes or replaces a node: the store is grow-only. -/
theorem putNode_sub {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) : s.sub s' := by
  obtain ⟨_, _, _, _, _, hcase⟩ := putNode_ok h
  intro d' m hm
  rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, _, _, rfl⟩
  · exact findIn_append_some hm
  · exact hm
  · exact hm

/-- After a `fresh` or `duplicate` put, the node is resident at its address. -/
theorem putNode_find {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (h : s.putNode n = .ok (o, d, s')) (ho : ∀ m, o ≠ .conflict m) : s'.find d = some n := by
  obtain ⟨_, _, _, _, _, hcase⟩ := putNode_ok h
  rcases hcase with ⟨_, hf, rfl⟩ | ⟨_, hf, rfl⟩ | ⟨k, hk, _, _, _⟩
  · show findIn (s.nodes ++ [(d, n)]) d = some n
    rw [findIn_append_none hf]
    simp [findIn]
  · exact hf
  · exact absurd hk (ho k)

/-- Closure survives every put: the resident nodes keep their edges, and a fresh node's edges
were resolved at admission. -/
theorem putNode_closed {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (hc : Closed s) (h : s.putNode n = .ok (o, d, s')) : Closed s' := by
  obtain ⟨_, _, _, hres, _, hcase⟩ := putNode_ok h
  have hsub := putNode_sub h
  rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, _, _, rfl⟩
  · intro d' m hm e he
    have hm' : findIn (s.nodes ++ [(d, n)]) d' = some m := hm
    rcases findIn_append_single hm' with hold | ⟨_, rfl, rfl⟩
    · exact resolves_mono hsub (hc d' m hold e he)
    · exact resolves_mono hsub (hres e he)
  · exact hc
  · exact hc

/-- The invariant a store built by `putNode` keeps: every resident node would be admitted into
the store around it, and sits at its own address. Every binding passes the result rule among all
bindings, shadowed ones included, because the conflict scan reads them all. -/
structure Store.Sound (s : Store) : Prop where
  version : ∀ d n, s.find d = some n → n.version = 0
  wf : ∀ d n, s.find d = some n → n.payload.WF
  refs : ∀ d n, s.find d = some n → n.malformedRef = false
  handles : ∀ d n, s.find d = some n → n.handleInContent = false
  addressed : ∀ d n, s.find d = some n → d = sha256 n.encode
  closed : Closed s
  results : ResultsOnce s.nodes

theorem empty_sound : Store.empty.Sound :=
  ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h), (fun _ _ h => nomatch h),
    (fun _ _ h => nomatch h), (fun _ _ h => nomatch h), empty_closed, (fun _ h => nomatch h)⟩

theorem putNode_sound {s : Store} {n : Node} {o : Outcome} {d : Digest} {s' : Store}
    (hs : s.Sound) (h : s.putNode n = .ok (o, d, s')) : s'.Sound := by
  obtain ⟨hwf, hv, hm, _, hd, hcase⟩ := putNode_ok h
  have hcl := putNode_closed hs.closed h
  have hm2 := putNode_ok_handleFree h
  have hr := putNode_ok_result h
  rcases hcase with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨k, _, _, _, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, hcl, resultsOnce_append hs.results hr⟩
    · intro d' m hm'
      rcases findIn_append_single (l := s.nodes) hm' with hold | ⟨_, _, rfl⟩
      · exact hs.version d' m hold
      · exact hv
    · intro d' m hm'
      rcases findIn_append_single (l := s.nodes) hm' with hold | ⟨_, _, rfl⟩
      · exact hs.wf d' m hold
      · exact hwf
    · intro d' m hm'
      rcases findIn_append_single (l := s.nodes) hm' with hold | ⟨_, _, rfl⟩
      · exact hs.refs d' m hold
      · exact hm
    · intro d' m hm'
      rcases findIn_append_single (l := s.nodes) hm' with hold | ⟨_, _, rfl⟩
      · exact hs.handles d' m hold
      · exact hm2
    · intro d' m hm'
      rcases findIn_append_single (l := s.nodes) hm' with hold | ⟨_, rfl, rfl⟩
      · exact hs.addressed d' m hold
      · exact hd
  · exact hs
  · exact hs

/-! ## The typed face: under `Content Document` -/

section Content

variable [Content Document]

/-- The typed put: the carrier's node, its address as a `Ref α`. -/
def Store.put {α : Type} [Content α] (a : α) (s : Store) : Except Admission (Outcome × Ref α × Store) :=
  match s.putNode (nodeOf a) with
  | .ok (o, d, s') => .ok (o, ⟨d⟩, s')
  | .error e => .error e

theorem put_ok {α : Type} [Content α] {a : α} {s : Store} {o : Outcome} {r : Ref α} {s' : Store}
    (h : s.put a = .ok (o, r, s')) :
    s.putNode (nodeOf a) = .ok (o, r.digest, s') ∧ r = address a := by
  unfold Store.put at h
  split at h
  · next o' d s'' hp =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨hp, ?_⟩
    obtain ⟨_, _, _, _, hd, _⟩ := putNode_ok hp
    exact Ref.ext hd
  · exact nomatch h

/-- A conflict: the store is unchanged and another node sits at the carrier's address. -/
theorem put_conflict {α : Type} [Content α] {a : α} {s : Store} {m : Node} {r : Ref α} {s' : Store}
    (h : s.put a = .ok (.conflict m, r, s')) :
    s' = s ∧ s.find r.digest = some m ∧ m ≠ nodeOf a := by
  obtain ⟨hp, _⟩ := put_ok h
  obtain ⟨_, _, _, _, _, hcase⟩ := putNode_ok hp
  rcases hcase with ⟨ho, _, _⟩ | ⟨ho, _, _⟩ | ⟨k, ho, hf, hne, hs⟩
  · exact nomatch ho
  · exact nomatch ho
  · injection ho with ho
    subst ho
    exact ⟨hs, hf, hne⟩

/-- Putting a carrier whose node is resident is a `duplicate` that changes nothing. The premises
are what the resident's own admission established. -/
theorem put_duplicate {α : Type} [Content α] {a : α} {s : Store}
    (hres : s.find (address a).digest = some (nodeOf a)) (hwf : (toVal a).WF)
    (hm : (nodeOf a).malformedRef = false) (hm2 : (nodeOf a).handleInContent = false)
    (hc : Closed s) (hr : ResultOnce s.nodes (nodeOf a)) :
    s.put a = .ok (.duplicate, address a, s) := by
  have hp := putNode_duplicate (s := s) (n := nodeOf a) hwf rfl hm hm2 (hc _ _ hres) hr hres
  unfold Store.put
  rw [hp]
  rfl

/-- A put leaves every resident node where it was. -/
theorem put_preserves {α : Type} [Content α] {a : α} {s : Store} {d : Digest} {n : Node}
    {o : Outcome} {r : Ref α} {s' : Store} (hd : s.find d = some n) (h : s.put a = .ok (o, r, s')) :
    s'.find d = some n :=
  putNode_sub (put_ok h).1 d n hd

end Content

/-! ## The roots plane -/

/-- The root with a name, if any. -/
def Store.root? (s : Store) (name : String) : Option Root := s.roots.find? fun r => r.name = name

/-! ## Admission and the outcomes, guarded

A genesis-shaped schema node (kind `schema`, zero spec) enters an empty store; a node whose spec
is that address enters fresh, then duplicates; a zero spec anywhere else dangles; a reference of
the wrong kind, a bad version and a malformed reference refuse; a hand-built occupant exhibits a
conflict; a root moves under compare-and-set. -/

/-- A stand-in for the genesis: kind `schema`, zero spec, any payload. -/
def probeSchema : Node := ⟨0, .schema, zeroDigest, .str "schema"⟩

/-- Its address. -/
def probeSchemaAddress : Digest := sha256 probeSchema.encode

/-- The census entry under the stand-in spec. -/
def probeEntry : Node := ⟨0, .«export», probeSchemaAddress, sampleEntry⟩

/-- Its address. -/
def probeEntryAddress : Digest := sha256 probeEntry.encode

/-- Whether a put answered a given outcome. -/
def outcomeIs (r : Except Admission (Outcome × Digest × Store)) (o : Outcome) : Bool :=
  match r with
  | .ok (o', _, _) => o' = o
  | .error _ => false

/-- Whether a put refused with a given reason. -/
def refusedWith (r : Except Admission (Outcome × Digest × Store)) (a : Admission) : Bool :=
  match r with
  | .error a' => a' = a
  | .ok _ => false

/-- The store after a put, or the store before it when the put refused. -/
def afterPut (s : Store) (n : Node) : Store :=
  match s.putNode n with
  | .ok (_, _, s') => s'
  | .error _ => s

/-- The stand-in genesis, then the entry. -/
def probeStore : Store := afterPut (afterPut Store.empty probeSchema) probeEntry

#guard outcomeIs (Store.empty.putNode probeSchema) .fresh
#guard outcomeIs ((afterPut Store.empty probeSchema).putNode probeEntry) .fresh
#guard outcomeIs (probeStore.putNode probeEntry) .duplicate
#guard outcomeIs (probeStore.putNode probeSchema) .duplicate
#guard probeStore.nodes.length = 2
#guard probeStore.find probeEntryAddress = some probeEntry
#guard probeStore.getNode probeSchemaAddress = some probeSchema
#guard probeStore.find zeroDigest = none
#guard refusedWith (Store.empty.putNode probeEntry) (.dangling probeSchemaAddress)
#guard refusedWith (probeStore.putNode ⟨0, .«export», zeroDigest, sampleEntry⟩) (.dangling zeroDigest)
#guard refusedWith (probeStore.putNode ⟨0, .tree, probeSchemaAddress, .ref 2 probeSchemaAddress.bytes⟩)
  (.wrongKind probeSchemaAddress .«export» .schema)
#guard outcomeIs (probeStore.putNode ⟨0, .tree, probeSchemaAddress, .ref 2 probeEntryAddress.bytes⟩) .fresh
#guard refusedWith (probeStore.putNode ⟨1, .«export», probeSchemaAddress, sampleEntry⟩) .badVersion
#guard refusedWith (probeStore.putNode ⟨0, .tree, probeSchemaAddress, .ref 127 probeEntryAddress.bytes⟩) .malformedRef
#guard refusedWith (probeStore.putNode ⟨0, .tree, probeSchemaAddress, .ref 2 (probeEntryAddress.bytes.drop 1)⟩) .malformedRef
#guard outcomeIs ((Store.mk [(probeSchemaAddress, probeSchema), (probeEntryAddress, ⟨0, .«export», probeSchemaAddress, .nat 1⟩)] []).putNode probeEntry)
  (.conflict ⟨0, .«export», probeSchemaAddress, .nat 1⟩)
#guard (afterPut (Store.mk [(probeSchemaAddress, probeSchema), (probeEntryAddress, ⟨0, .«export», probeSchemaAddress, .nat 1⟩)] []) probeEntry).nodes.length = 2

end Effect4.Store

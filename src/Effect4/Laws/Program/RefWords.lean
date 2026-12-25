import Effect4.Laws.Program.TracedMoves
import Effect4.Laws.Machine.RefFootprint
import Effect4.Laws.Contracts.FramePath

/-!
Concept: store-typing R4 and reactive-scheduling R11.
Question: cell-invariant-from-write-sites, serving the original application accounting goals.
Consumer: the shared primitive producer's actual store projection and its RefTransfer reader.
This relation annotates existing labels, using Contracts.Path over existing reference heaps.
Each executed operation retains its actual answer. A quiet annotation retains the whole heap.
The fold observes references only. It supplies no source permission, progress, or host agreement.
-/
set_option autoImplicit false
namespace Effect4.Program.Moves.RefWords
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Moves

abbrev Annotation := MoveLabel × Option (SyncOp × Val)

/-- The reference reading is total. The edge certificate admits only actual successful operations. -/
def applyRow (heap : RefHeap) (row : Option (SyncOp × Val)) : RefHeap :=
  match row with
  | none => heap
  | some (op, _) => match refStep op heap with
    | none => heap
    | some (_, next) => next

inductive Edge : RefHeap → RefHeap → Annotation → Prop where
  | quiet (label : MoveLabel) (heap : RefHeap) : Edge heap heap (label, none)
  | sync (label : MoveLabel) (op : SyncOp) (answer : Val) (before after : Stores)
      (source : label.kind = .answer (.sync (.op op)) (.success answer) ∨
        label.kind = .answer (.sync (.store (.op op))) (.success answer))
      (actual : syncOpStep op before = some (after, answer)) :
      Edge before.refs after.refs (label, some (op, answer))

theorem Edge.applies {before after : RefHeap} {label : Annotation}
    (edge : Edge before after label) : applyRow before label.2 = after := by
  cases edge with
  | quiet => rfl
  | sync label op answer before after source actual =>
    have projected := syncOpStep_refProjection actual
    cases result : refStep op before.refs with
    | none =>
      rw [result] at projected
      simpa only [applyRow, result] using projected.symm
    | some pair =>
      rw [result] at projected
      simp only [applyRow, result]
      exact congrArg Prod.snd projected

def run (labels : List Annotation) (heap : RefHeap) : RefHeap :=
  labels.foldl (fun current label => applyRow current label.2) heap

def cells (labels : List Annotation) : List RefKey :=
  labels.filterMap fun label => label.2.bind fun row => row.1.refFootprint row.2

theorem Edge.refPeek_other {before after : RefHeap} {label : Annotation}
    (edge : Edge before after label) (cell : RefKey)
    (outside : label.2.bind (fun row => row.1.refFootprint row.2) ≠ some cell) :
    refPeek after cell = refPeek before cell := by
  cases edge with
  | quiet => rfl
  | sync label op answer before after source actual =>
    exact syncOpStep_refPeek_other actual cell outside

/-- The annotation strengthens the existing labelled word without changing its frame relation. -/
def Certified (id : FiberId) (m : NativeMachine) (f : NFrame) (n : NativeMachine) (g : NFrame) :
    Prop :=
  ∃ labels : List Annotation,
    LabelledMoves id (labels.map Prod.fst) f g ∧
    Contracts.Path Edge m.state.refs n.state.refs labels ∧
    n.trace = m.trace ++ events (labels.map Prod.fst)

theorem quiet_path {labels : List MoveLabel} (heap : RefHeap) :
    Contracts.Path Edge heap heap (labels.map fun label => (label, none)) := by
  induction labels with
  | nil => exact .nil heap
  | cons label labels ih => exact .cons (.quiet label heap) ih

theorem Certified.of_refs {id : FiberId} {m n : NativeMachine} {f g : NFrame}
    (shape : TracedMoves id m f n g) (refs : n.state.refs = m.state.refs) :
    Certified id m f n g := by
  obtain ⟨labels, moves, trace⟩ := shape
  refine ⟨labels.map (fun label => (label, none)), ?_, ?_, ?_⟩
  · simpa only [List.map_map, Function.comp_def, List.map_id'] using moves
  · rw [refs]
    exact quiet_path _
  · simpa only [List.map_map, Function.comp_def, List.map_id'] using trace

theorem Certified.trans {id : FiberId} {m n o : NativeMachine} {f g h : NFrame}
    (first : Certified id m f n g) (second : Certified id n g o h) : Certified id m f o h := by
  obtain ⟨left, leftMoves, leftPath, leftTrace⟩ := first
  obtain ⟨right, rightMoves, rightPath, rightTrace⟩ := second
  refine ⟨left ++ right, ?_, leftPath.append rightPath, ?_⟩
  · simpa only [List.map_append] using leftMoves.trans rightMoves
  · rw [List.map_append, events_append, rightTrace, leftTrace, List.append_assoc]

/-- A represented synchronous operation supplies its exact answer label and store edge. -/
theorem Certified.sync (id : FiberId) (m : NativeMachine) (frame : NFrame) (op : SyncOp)
    (answer : Val) (after : Stores)
    (source : frame.current = .sync (.op op) ∨ frame.current = .sync (.store (.op op)))
    (actual : syncOpStep op m.state = some (after, answer)) :
    Certified id m frame {m with state := after} {frame with current := .success answer} := by
  let label : MoveLabel := ⟨.answer frame.current (.success answer), []⟩
  refine ⟨[(label, some (op, answer))], .single (.answer frame (.success answer) [] rfl), ?_, ?_⟩
  · apply Contracts.Path.cons (Edge.sync label op answer m.state after ?_ actual) (.nil after.refs)
    rcases source with direct | stored
    · exact .inl (congrArg (fun input => MoveKind.answer input (.success answer)) direct)
    · exact .inr (congrArg (fun input => MoveKind.answer input (.success answer)) stored)
  · exact (List.append_nil _).symm

end Effect4.Program.Moves.RefWords

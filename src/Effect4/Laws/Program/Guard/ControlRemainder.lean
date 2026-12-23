import Effect4.Laws.Program.Guard.Core
import Effect4.Laws.Program.Guard.RegistrationQueue

/-! Remaining control-case wrappers.
Proof graph: registration-tail transport through the nine command branches;
unchanged interruption fields through update/postTask/drainOwed; reserved resume
keys exclude outstanding external requests; the five observation wrappers then
feed the owning agent's driver induction. No outer driver proof is claimed. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Effect4.Program.Guard.ControlRemainder
open Effect4 Effect4.Machine Effect4.Program Effect4.Program.Guard
open Effect4.Program.Guard.RegistrationQueue

/-- Resume never creates an external request; its replacement is unparked. -/
theorem requestOf_driveStep_resume_subset (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (target : FiberId) (offered : Nat) (answer : NCode) (rest : List NCmd)
    (fiber : FiberId) (token : Nat) (request : NativeOp × Val) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber token = some request →
      requestOf m fiber token = some request := by
  letI := evaluatorFor p table
  cases lookup : m.fiber? target with
  | none => simp only [driveStep, lookup]; exact fun h => h
  | some f =>
    cases park : f.parked with
    | notParked => simp only [driveStep, lookup, park]; exact fun h => h
    | withGuard guarded =>
      simp only [driveStep, lookup, park]
      split
      · exact requestOf_update_unparked_subset m _ rfl fiber token request
      · exact fun h => h

/-- A reserved resume key cannot be the key of any outstanding external request. -/
theorem requestOf_driveStep_resume_reserved (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (target : FiberId) (offered : Nat) (answer : NCode) (rest : List NCmd)
    (reserved : ReservedKeys m [(target, offered)]) (fiber : FiberId) (token : Nat) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber token =
      requestOf m fiber token := by
  letI := evaluatorFor p table
  cases before : requestOf m fiber token with
  | none =>
    cases after : requestOf (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber token with
    | none => rfl
    | some request =>
      have old := requestOf_driveStep_resume_subset p table m target offered answer rest fiber token request after
      rw [before] at old
      cases old
  | some request =>
    apply driveStep_resume_wrong_key p table m fiber target token offered request answer rest before
    by_cases other : target = fiber
    · right
      intro same
      exact reserved.disjoint fiber token request before
        (List.mem_singleton.mpr (by simp only [other, same]))
    · exact Or.inl other

/-- Ordinary command queues supply the reserved-head premise internally. -/
theorem requestOf_driveStep_resume (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (target : FiberId) (offered : Nat) (answer : NCode) (rest : List NCmd)
    (queue : GuardQueue p table m (.resume target offered answer :: rest))
    (fiber : FiberId) (token : Nat) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber token =
      requestOf m fiber token := by
  letI := evaluatorFor p table
  apply requestOf_driveStep_resume_reserved p table m target offered answer rest
  exact reservedKeys_subset queue.keys (by
    intro key member
    exact List.mem_append_left _ member)

theorem requestOf_driveStep_wake (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (list : WakeKey) (phase : WakePhase) (rest : List NCmd)
    (fiber : FiberId) (token : Nat) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.wake list phase) rest).1 fiber token =
      requestOf m fiber token := by
  letI := evaluatorFor p table
  rfl

theorem requestOf_driveStep_raceCancel (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (raceId : Nat) (host : FiberId) (yielding : Bool)
    (remaining visited : List FiberId) (rest : List NCmd) (fiber : FiberId) (token : Nat) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m
      (.raceCancel raceId host yielding remaining visited) rest).1 fiber token = requestOf m fiber token := by
  letI := evaluatorFor p table
  cases remaining <;> simp only [driveStep]
  all_goals repeat' first | rfl | split

/-- Exact request equality already in GuardCore supplies the evaluate case. -/
theorem requestOrInterrupted_driveStep_evaluate (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (target : FiberId) (rest : List NCmd)
    (fiber : FiberId) (token : Nat) (request : NativeOp × Val)
    (h : requestOf m fiber token = some request) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.evaluate target) rest).1 fiber token = some request ∨
      InterruptedAt (driveStep (interpOf p table) m (.evaluate target) rest).1 fiber := by
  letI := evaluatorFor p table
  exact Or.inl ((requestOf_driveStep_evaluate p table m target fiber token rest).trans h)

theorem requestOrInterrupted_driveStep_resume (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (target : FiberId) (offered : Nat) (answer : NCode) (rest : List NCmd)
    (queue : GuardQueue p table m (.resume target offered answer :: rest))
    (fiber : FiberId) (token : Nat) (request : NativeOp × Val)
    (h : requestOf m fiber token = some request) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber token = some request ∨
      InterruptedAt (driveStep (interpOf p table) m (.resume target offered answer) rest).1 fiber := by
  letI := evaluatorFor p table
  exact Or.inl ((requestOf_driveStep_resume p table m target offered answer rest queue fiber token).trans h)

theorem requestOrInterrupted_driveStep_wake (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (list : WakeKey) (phase : WakePhase) (rest : List NCmd)
    (fiber : FiberId) (token : Nat) (request : NativeOp × Val)
    (h : requestOf m fiber token = some request) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m (.wake list phase) rest).1 fiber token = some request ∨
      InterruptedAt (driveStep (interpOf p table) m (.wake list phase) rest).1 fiber := by
  letI := evaluatorFor p table
  exact Or.inl ((requestOf_driveStep_wake p table m list phase rest fiber token).trans h)

theorem requestOrInterrupted_driveStep_raceCancel (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (raceId : Nat) (host : FiberId) (yielding : Bool)
    (remaining visited : List FiberId) (rest : List NCmd)
    (fiber : FiberId) (token : Nat) (request : NativeOp × Val)
    (h : requestOf m fiber token = some request) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m
      (.raceCancel raceId host yielding remaining visited) rest).1 fiber token = some request ∨
      InterruptedAt (driveStep (interpOf p table) m
        (.raceCancel raceId host yielding remaining visited) rest).1 fiber := by
  letI := evaluatorFor p table
  exact Or.inl ((requestOf_driveStep_raceCancel p table m raceId host yielding remaining visited rest fiber token).trans h)

/-- Exact request equality already in GuardCore supplies the drainDue case. -/
theorem requestOrInterrupted_driveStep_drainDue (p : NativeEff) (table : RowTable)
    (m : NativeMachine) (rest : List NCmd) (fiber : FiberId) (token : Nat) (request : NativeOp × Val)
    (h : requestOf m fiber token = some request) :
    letI := evaluatorFor p table
    requestOf (driveStep (interpOf p table) m .drainDue rest).1 fiber token = some request ∨
      InterruptedAt (driveStep (interpOf p table) m .drainDue rest).1 fiber := by
  letI := evaluatorFor p table
  exact Or.inl ((requestOf_driveStep_drainDue p table m rest fiber token).trans h)

end Effect4.Program.Guard.ControlRemainder

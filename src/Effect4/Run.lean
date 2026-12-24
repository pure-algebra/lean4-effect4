import Effect4.Run.Basic
import Effect4.Run.Tape
import Effect4.Run.Event
import Effect4.Run.Live
import Effect4.Run.View
import Effect4.Run.Tree
import Effect4.Run.Method
import Effect4.Run.Runner

/-!
# Effect4.Run — the entry module for running a built program (decisions row 332)

A user who runs a program imports this module. It re-exports the run API
(`src/Effect4/Run/Basic.lean`: a run opened from a built program, its rows, its journal and the
reactor's loop), the hosts (`src/Effect4/Run/Method.lean`: a row answered by a function over Lean
types; `src/Effect4/Run/Runner.lean`: two reactors side by side, the session's queue, a list of
answers) and what a tool reads off a run (`src/Effect4/Run/Tape.lean`: the machine's view, the raw
replay and the tape). It declares nothing.
-/

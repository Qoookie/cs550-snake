import LeanTui
import LeanEffects.Command
import Logic

open LeanTui
open LeanEffects

structure SnakeModel where
  size : Size
  state : SnakeState := initialState
  terminalOutputChars : Nat := 0

/-- Provides a usable terminal size when the actual terminal size cannot be read. -/
def fallbackSize : Size :=
  { rows := 13, cols := 13 }

/-- Creates the initial chess model for a terminal size. -/
def initModel (size : Size) : SnakeModel :=
  { size := size }

/-- Handles one key press and returns the app-loop step for the chess demo. -/
def updateChess (key : Key) (model : SnakeModel) : Step SnakeModel :=
  match key with
  | Key.escape | Key.char 'q' => Step.quit model
  | Key.ctrl 'l' => Step.redrawFull model
  | Key.char 'r' => Step.redrawFull { model with state := initialState }
  | _ =>
      match model.state.winner with
      | some _ => Step.continue model
      | none =>
          match key with
          | Key.up => Step.continue { model with state := applyMove { model.state with action := Action.up } }
          | Key.right => Step.continue { model with state := applyMove { model.state with action := Action.right } }
          | Key.down => Step.continue { model with state := applyMove { model.state with action := Action.down } }
          | Key.left => Step.continue { model with state := applyMove { model.state with action := Action.left } }
          | _ => Step.continue model

/-- Style for the top title and control hint. -/
def titleStyle : Style := { fg := some Color.cyan, bold := true }
/-- Style for row labels, column labels, and status labels. -/
def labelStyle : Style := { fg := some Color.yellow, bold := true }
/-- Style for light board squares. -/
def wallStyle : Style := { fg := some Color.black, bg := some Color.magenta, bold := false }
/-- Style for dark board squares. -/
def appleStyle : Style := { fg := some Color.black, bg := some Color.red, bold := false }
/-- Style for dark board squares. -/
def snakeStyle : Style := { fg := some Color.black, bg := some Color.green, bold := false }
/-- Style used to highlight the current cursor square. -/
def cursorStyle : Style := { fg := some Color.black, bg := some Color.orange, bold := true }
/-- Style used to highlight the currently selected square. -/
def selectedStyle : Style := { fg := some Color.black, bg := some Color.yellow, bold := true }

/-- Writes wrapped lines starting at a row and returns the next unused row. -/
def putWrappedLines
    (screen : Screen) (row col index : Nat) (lines : Array String) (style : Style) :
    Screen × Nat :=
  if index >= lines.size then
    (screen, row + index)
  else
    let screen := screen.putString (row + index) col (lines.getD index "") style
    putWrappedLines screen row col (index + 1) lines style
termination_by lines.size - index


/-- Writes a three-column board cell with the piece centered inside it. -/
def putCell (screen : Screen) (row col : Nat) (ch : Char) (style : Style) : Screen :=
  let screen := screen.putChar row col ' ' style
  let screen := screen.putChar row (col + 1) ch style
  screen.putChar row (col + 2) ' ' style

def renderSquares (screen : Screen) (squares : Array Square) (style : Style) : Screen :=
  squares.foldl (fun screen sq => screen.putString (sq.row + 2) sq.col " " style) screen

def renderWall (screen : Screen) (squares : Array Square) : Screen :=
  renderSquares screen squares wallStyle

def renderSnake (screen : Screen) (squares : Array Square) : Screen :=
  renderSquares screen squares snakeStyle

def renderApple (screen : Screen) (sq : Square) : Screen :=
  renderSquares screen #[sq] appleStyle

def renderBoard (screen : Screen) (state : SnakeState) (row : Nat) : Screen :=

  let screen := screen.putString 0 0 "Correct Snake" titleStyle
  let screen := renderWall screen state.board.wall
  let screen := renderSnake screen state.board.snake
  renderApple screen state.board.apple


/-- Converts the current chess model into a full terminal screen. -/
def renderGame (model : SnakeModel) : Screen :=
  let screen := Screen.blank model.size
  let width := model.size.cols
  let state := model.state
  let currentLine :=
    match state.winner with
    | some winner => "win"
    | none =>
      toString state.turnCount ++ " moves"
  let screen := screen.putString 0 0 "Correct Snake" titleStyle
  let screen := screen.putString 1 0 "Click, arrows, Enter, ESC."
    Style.plain
  renderBoard screen state 0

/-- Assembles the LeanTui app record for the chess demo. -/
def snakeApp (size : Size) : App SnakeModel NoEffect :=
  { init := initModel size
    view := renderGame
    update := fun key model => pure (updateChess key model)
    resize := fun size model => { model with size := size }
    terminalOutput := fun count model => { model with terminalOutputChars := count }
    mouse := false }

/-- Detects the terminal size and runs the chess demo. -/
def main (_args : List String) : IO Unit := do
  let size := (← Terminal.size?).getD fallbackSize
  App.run NoEffect.interpret (snakeApp size)

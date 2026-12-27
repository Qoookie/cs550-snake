import Demo.Chess.ProofTools

def SIDE : Nat := 11

inductive Material where
  | wall
  | apple
  | snake
deriving BEq, Repr

structure Square where
  row : Nat
  col : Nat
deriving BEq, Repr, Inhabited

inductive Action where
  | up
  | right
  | down
  | left
deriving BEq, Repr

structure Board where
  snake: Array Square
  apple: Square
  wall: Array Square
deriving BEq, Repr


/--
Complete mutable state for the snake.

The board uses row-major indexing over an 8 by 8 grid. The remaining fields track
the UI cursor/selection, whose turn it is, the compact move log, and the rule
state needed for castling and en passant.
-/
structure SnakeState where
  /-- The 11x11 board squares in row-major order, with `none` for empty squares. -/
  board : Board
  /-- next Actio selected -/
  action : Action := Action.left
  /-- Number of actiond. -/
  turnCount : Nat := 1
  /-- Compact history of applied moves, used for display rather than replay. -/
  moveHistory: Array Action := #[]
  /-- Has the snake fill the whole board -/
  winner : Option Bool := none

/-- Clamps a natural number into the zero-based range below `limit`. -/
def clampTo (limit value : Nat) : Nat :=
  if limit == 0 then 0 else if value >= limit then limit - 1 else value

/-- Converts a square coordinate into the board array's row-major index. -/
def boardIndex (sq : Square) : Nat :=
  sq.row * SIDE + sq.col

/-- Checks whether a square is inside the 8 by 8 chess board. -/
def onBoard (sq : Square) : Bool :=
  sq.row < SIDE && sq.col < SIDE

/-- Looks up the material on a square, returning `none` for empty or out-of-bounds squares. -/
def boardGet (board : Board) (sq : Square) : Option Material :=
  if onBoard sq then
    if board.wall.contains sq then
      Material.wall
    else if board.snake.contains sq then
      Material.snake
    else if board.apple == sq then
      Material.apple
    else
      none
  else
    none

def boardLookUp (board : Board) (sq : Square) (mat : Material) : Bool :=
  boardGet board sq == mat

/-- Looks up the material on a square, returning `none` for empty or out-of-bounds squares. -/
def boardGetMat (board : Board) (mat : Material) : Option Square :=
  let rec lookUp (board : Board) (mat: Material) (row col : Nat) : Option Square :=
    if row >= SIDE then
      none
    else if col >= SIDE then
      lookUp board mat (row + 1) 0
    else
      if boardGet board {row := row, col := col} == mat then
        some {row := row, col := col}
      else
        lookUp board mat row (col + 1)
  lookUp board mat 0 0


/-- Places board sides.-/

def fillCol (row start stop: Nat) : Array Square :=
  (start...stop).toArray.map fun col => {row := row, col := col }

def fillRow(col start stop: Nat) : Array Square :=
  (start...stop).toArray.map fun row => {row := row, col := col }

/-- Builds the standard starting chess position. -/
def initialBoard : Board :=
  let snake : Array Square := #[{row := 5, col := 2}]
  let apple : Square := {row := 5, col := 9}
  let wall := fillRow 0 0 SIDE ++ fillRow (SIDE-1) 0 SIDE  ++ fillCol 0 1 (SIDE-1) ++ fillCol (SIDE-1) 1 (SIDE-1)
  { snake := snake, apple := apple, wall := wall }

/-- Builds a fresh game state in the standard starting position. -/
def initialState : SnakeState :=
  { board := initialBoard }

/-- Computes the absolute difference between two natural numbers. -/
def absDiff (a b : Nat) : Nat :=
  if a >= b then a - b else b - a

/-- If two natural numbers have zero absolute difference, they are equal. -/
theorem absDiff_eq_zero {a b : Nat} (h : absDiff a b = 0) : a = b := by
  unfold absDiff at h
  split at h
  next hge => omega
  next hnge => omega

/-- Checks whether two squares share a row or column. -/
def sameSquare (src dst : Square) : Bool :=
  src.row == dst.row && src.col == dst.col


/-- Moves one square by one king-like step toward a target square. -/
def step (src: Square) (action: Action) : Square :=
  match action with
  | .up => { row := src.row - 1, col := src.col }
  | .right => { row := src.row, col := src.col + 1 }
  | .down => { row := src.row + 1, col := src.col }
  | .left => { row := src.row, col := src.col - 1 }



/-- Applies a move -/
def applyMove (state : SnakeState) : SnakeState :=
  let newHead : Square := step (state.board.snake[0]!) state.action
  let tail Square := state.board.snake.back
  let newBoard : Board :=
    if (newHead == state.board.apple) then
      let newSnake : Array Square := #[newHead] ++ state.board.snake
      let newApple : Square := { col := 1, row := 1 }
      { snake := newSnake, apple := newApple, wall := state.board.wall }
    else
      let newSnake := (#[newHead] ++ state.board.snake).pop
      { snake := newSnake, apple := state.board.apple, wall := state.board.wall }

  let win : Option Bool :=
    if (newBoard.snake.size == ((SIDE*SIDE) - state.board.wall.size)) then
      true
    else if (newBoard.snake.extract 1 newBoard.snake.size).contains newHead || Array.contains newBoard.wall newHead then
      false
    else
      none


  {board := newBoard, action := state.action, winner := win, turnCount := (state.turnCount + 1) }

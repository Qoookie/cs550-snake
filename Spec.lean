import Logic

namespace Spec



-- randomness not inside the tick !! so the apple : an argument.
--abbrev StepFn := SnakeState → IO SnakeState

abbrev StepFn := SnakeState → Square → SnakeState

def Inside (c : Square) : Prop := c.row < SIDE ∧ c.col < SIDE

def Free (wall : Array Square) (c : Square) : Prop := Inside c ∧ c ∉ wall

def Bordered (wall : Array Square) : Prop :=
  ∀ c, Inside c → (c.row = 0 ∨ c.col = 0 ∨ c.row = SIDE - 1 ∨ c.col = SIDE - 1) → c ∈ wall

--def Adjacent (a b : Square) : Prop := ∃ d : Action, _root_.step a d = b

def Adjacent (a b : Square) : Prop := a ≠ b ∧ ∃ d : Action, _root_.step a d = b

def Chain (p : List Square) : Prop :=
  ∀ i, (h : i + 1 < p.length) → Adjacent (p[i]'(by omega)) (p[i + 1])

def Filled (wall snake : Array Square) : Prop := ∀ c, Free wall c → c ∈ snake

def SpawnOk (wall snake : Array Square) (a : Square) : Prop := Free wall a ∧ a ∉ snake

-- one tick

def head (s : SnakeState) : Square := s.board.snake[0]!

def target (s : SnakeState) : Square := _root_.step (head s) s.action

def Eats (s : SnakeState) : Prop := target s = s.board.apple

-- todo : No len 2 snake reversal
--def Blocked (s : SnakeState) : Prop :=
-- ¬ Free s.board.wall (target s) ∨ target s ∈ s.board.snake.pop

def Blocked (s : SnakeState) : Prop :=
  ¬ Free s.board.wall (target s) ∨ target s ∈ s.board.snake.pop ∨
    (s.board.snake.size = 2 ∧ target s = s.board.snake[1]!)

def grown (s : SnakeState) : Array Square := #[target s] ++ s.board.snake

def moved (s : SnakeState) : Array Square := #[target s] ++ s.board.snake.pop

/-- `next` only matters, and must only be legal, when an apple is eaten without winning. -/
def ValidNext (s : SnakeState) (next : Square) : Prop :=
  Eats s → ¬ Filled s.board.wall (grown s) → SpawnOk s.board.wall (grown s) next

structure CorrectStep (step : StepFn) : Prop where
  frozen : ∀ s n, s.winner ≠ none → step s n = s
  walls : ∀ s n, (step s n).board.wall = s.board.wall
  action : ∀ s n, (step s n).action = s.action
  counts : ∀ s n, s.winner = none → (step s n).turnCount = s.turnCount + 1
  lose : ∀ s n, s.winner = none → Blocked s →
    (step s n).winner = some false ∧ (step s n).board = s.board
  move : ∀ s n, s.winner = none → ¬ Blocked s → ¬ Eats s →
    (step s n).board.snake = moved s ∧ (step s n).board.apple = s.board.apple ∧
    (step s n).winner = none
  eat : ∀ s n, s.winner = none → ¬ Blocked s → Eats s →
    (step s n).board.snake = grown s
  eatWin : ∀ s n, s.winner = none → ¬ Blocked s → Eats s →
    Filled s.board.wall (grown s) → (step s n).winner = some true
  eatSpawn : ∀ s n, s.winner = none → ¬ Blocked s → Eats s →
    ¬ Filled s.board.wall (grown s) → SpawnOk s.board.wall (grown s) n →
    (step s n).winner = none ∧ (step s n).board.apple = n

-- les invariants

structure Inv (s : SnakeState) : Prop where
  bordered : Bordered s.board.wall
  nonempty : 0 < s.board.snake.size
  onFree : ∀ c ∈ s.board.snake, Free s.board.wall c
  noOverlap : s.board.snake.toList.Nodup
  connected : Chain s.board.snake.toList
  apple : s.winner ≠ some true → SpawnOk s.board.wall s.board.snake s.board.apple
  won : s.winner = some true ↔ Filled s.board.wall s.board.snake

  --apple : SpawnOk s.board.wall s.board.snake s.board.apple


def PreservationSpec (step : StepFn) : Prop :=
  ∀ s n, Inv s → ValidNext s n → Inv (step s n)

-- map play

def start (wall : Array Square) (h apple : Square) : SnakeState :=
  { board := { snake := #[h], apple := apple, wall := wall } }

def InitSpec : Prop :=
  ∀ wall h a, Bordered wall → Free wall h → SpawnOk wall #[h] a → Inv (start wall h a)

-- useless, I can probably remove it
--def SizeMonotoneSpec (step : StepFn) : Prop :=
--  ∀ s n, Inv s → s.board.snake.size ≤ (step s n).board.snake.size

inductive Reachable (step : StepFn) (s₀ : SnakeState) : SnakeState → Prop where
  | refl : Reachable step s₀ s₀
  | tick {s} (d : Action) (n : Square) :
      Reachable step s₀ s → ValidNext { s with action := d } n →
      Reachable step s₀ (step { s with action := d } n)
--def Wins (step : StepFn) (s : SnakeState) : Prop :=
--  s.winner = some true ∨
--  ∃ d, ∀ n, ValidNext { s with action := d } n →
--    Wins step (step { s with action := d } n) --todo try something else for the recursion

inductive Wins (step : StepFn) : SnakeState → Prop where
  | done {s} : s.winner = some true → Wins step s
  | play {s} (d : Action) : s.winner = none →
      (∀ n, ValidNext { s with action := d } n → Wins step (step { s with action := d } n)) →
      Wins step s

def Possible (step : StepFn) (wall : Array Square) : Prop :=
  ∃ h a, Free wall h ∧ SpawnOk wall #[h] a ∧
    ∃ s, Reachable step (start wall h a) s ∧ s.winner = some true

def Guaranteed (step : StepFn) (wall : Array Square) : Prop :=
  ∃ h, Free wall h ∧ ∀ a, SpawnOk wall #[h] a → Wins step (start wall h a)


-- Map properties

def HamiltonianPath (wall : Array Square) (p : List Square) : Prop :=
  p.Nodup ∧ (∀ c, c ∈ p ↔ Free wall c) ∧ Chain p

def HamiltonianCycle (wall : Array Square) (p : List Square) : Prop :=
  HamiltonianPath wall p ∧ 2 < p.length ∧
  ∃ a b, p.head? = some a ∧ p.getLast? = some b ∧ Adjacent b a

/-- A free square with exactly one free neighbour. -/
def DeadEnd (wall : Array Square) (c : Square) : Prop :=
  Free wall c ∧ ∃ m, (Free wall m ∧ Adjacent c m) ∧ ∀ m', Free wall m' → Adjacent c m' → m' = m

def AtLeastFree (k : Nat) (wall : Array Square) : Prop :=
  ∃ l : List Square, l.Nodup ∧ l.length = k ∧ ∀ c ∈ l, Free wall c

--theorems to prove

def VictoryIsPathSpec (step : StepFn) : Prop :=
  ∀ wall h a s, Bordered wall → Free wall h → SpawnOk wall #[h] a →
    Reachable step (start wall h a) s → s.winner = some true →
    HamiltonianPath wall s.board.snake.toList

def NoPathImpossibleSpec (step : StepFn) : Prop :=
  ∀ wall, Bordered wall → (¬ ∃ p, HamiltonianPath wall p) → ¬ Possible step wall

def PathPossibleSpec (step : StepFn) : Prop :=
  ∀ wall, Bordered wall → AtLeastFree 2 wall → (∃ p, HamiltonianPath wall p) → Possible step wall

def CycleGuaranteedSpec (step : StepFn) : Prop :=
  ∀ wall, Bordered wall → (∃ p, HamiltonianCycle wall p) → Guaranteed step wall

def DeadEndNotGuaranteedSpec (step : StepFn) : Prop :=
  ∀ wall, Bordered wall → AtLeastFree 3 wall → (∃ c, DeadEnd wall c) → ¬ Guaranteed step wall

def ColorNoPathSpec : Prop :=
  ∀ wall (l : List Square), l.Nodup → (∀ c, c ∈ l ↔ Free wall c) →
    (l.countP (fun c => (c.row + c.col) % 2 == 0) + 2 ≤ l.countP (fun c => (c.row + c.col) % 2 == 1) ∨
     l.countP (fun c => (c.row + c.col) % 2 == 1) + 2 ≤ l.countP (fun c => (c.row + c.col) % 2 == 0)) →
    ¬ ∃ p, HamiltonianPath wall p

end Spec

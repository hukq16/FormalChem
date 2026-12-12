import Mathlib.Algebra.Order.Group.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Order.Bounds.Basic

/-!
# Optimal global and local sequence alignment

Lists store prefixes newest residue first: cons extends a prefix by one residue.
A column consumes at least one residue. Scores are additive, and a three-state
boundary records whether the next column continues a gap. We charge the opening
at the newest end of each run. With constant gap charges a run of length k costs
one opening and k - 1 extensions. Equal charges give the linear model.

The row builder retains the preceding row and constructs each new cell from its
three neighbors. The same grid traversal selects the best local endpoint.
Reference: Durbin, Eddy, Krogh and Mitchison, Biological Sequence Analysis,
chapter 2 (1998).
-/

namespace ChemPaperLib.Biochemistry.SequenceAlignmentOptimality

universe u v w

variable {A : Type u} {B : Type v} {R : Type w}

/-- Boundary condition from the adjacent newer column. -/
inductive Boundary where
  | neutral | leftGap | rightGap
  deriving DecidableEq

/-- Substitution scores and the two directional opening and extension scores. -/
structure Scoring (A : Type u) (B : Type v) (R : Type w) where
  subst : A → B → R
  openLeft : A → R
  extendLeft : A → R
  openRight : B → R
  extendRight : B → R

def Scoring.left (s : Scoring A B R) (q : Boundary) (x : A) : R :=
  if q = .leftGap then s.extendLeft x else s.openLeft x

def Scoring.right (s : Scoring A B R) (q : Boundary) (y : B) : R :=
  if q = .rightGap then s.extendRight y else s.openRight y

/-- Global paths reach the origin. Local paths may stop at any prefix pair. -/
inductive Alignment (localMode : Bool) : List A → List B → Type (max u v) where
  | origin : Alignment localMode [] []
  | restart {xs ys} : localMode = true → Alignment localMode xs ys
  | pair {xs ys} (x : A) (y : B) : Alignment localMode xs ys →
      Alignment localMode (x :: xs) (y :: ys)
  | left {xs ys} (x : A) : Alignment localMode xs ys → Alignment localMode (x :: xs) ys
  | right {xs ys} (y : B) : Alignment localMode xs ys → Alignment localMode xs (y :: ys)

variable {m : Bool} {xs : List A} {ys : List B}

def score [AddMonoid R] (s : Scoring A B R) :
    {xs : List A} → {ys : List B} → Alignment m xs ys → Boundary → R
  | _, _, .origin, _ => 0
  | _, _, .restart _, _ => 0
  | _, _, .pair x y p, _ => score s p .neutral + s.subst x y
  | _, _, .left x p, q => score s p .leftGap + s.left q x
  | _, _, .right y p, q => score s p .rightGap + s.right q y

/- A dependent row holds cells for all prefixes of its second sequence. -/
private def Row {B : Type v} (F : List B → Type w) : List B → Type w
  | [] => F []
  | y :: ys => F (y :: ys) × Row F ys

private def top {F : List B → Type w} : (ys : List B) → Row F ys → F ys
  | [], a => a
  | _ :: _, a => a.1

private structure Grid (F : List A → List B → Type w) where
  zero : F [] []
  down : ∀ x xs, F xs [] → F (x :: xs) []
  across : ∀ y ys, F [] ys → F [] (y :: ys)
  inner : ∀ x xs y ys, F xs ys → F xs (y :: ys) → F (x :: xs) ys → F (x :: xs) (y :: ys)

private def firstRow {F : List A → List B → Type w} (g : Grid F) :
    (ys : List B) → Row (F []) ys
  | [] => g.zero
  | y :: ys =>
    let west := firstRow g ys
    (g.across y ys (top ys west), west)

private def nextRow {F : List A → List B → Type w} (g : Grid F) (x : A) (xs : List A) :
    (ys : List B) → Row (F xs) ys → Row (F (x :: xs)) ys
  | [], above => g.down x xs above
  | y :: ys, above =>
    let west := nextRow g x xs ys above.2
    (g.inner x xs y ys (top ys above.2) above.1 (top ys west), west)

private def rows {F : List A → List B → Type w} (g : Grid F) :
    (xs : List A) → (ys : List B) → Row (F xs) ys
  | [], ys => firstRow g ys
  | x :: xs, ys => nextRow g x xs ys (rows g xs ys)

private theorem rows_tail {F : List A → List B → Type w} (g : Grid F)
    (xs : List A) (y : B) (ys : List B) : (rows g xs (y :: ys)).2 = rows g xs ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (nextRow g x xs ys) ih

private def cell {F : List A → List B → Type w} (g : Grid F) (xs : List A) (ys : List B) :=
  top ys (rows g xs ys)

private theorem cell_inner {F : List A → List B → Type w} (g : Grid F) (x : A)
    (xs : List A) (y : B) (ys : List B) :
    cell g (x :: xs) (y :: ys) =
      g.inner x xs y ys (cell g xs ys) (cell g xs (y :: ys)) (cell g (x :: xs) ys) := by
  unfold cell
  simp only [rows, top, nextRow, rows_tail]

/-- Each stored numerical value carries its traceback and a score certificate. -/
structure Entry [AddMonoid R] (s : Scoring A B R) (m : Bool)
    (xs : List A) (ys : List B) (q : Boundary) where
  value : R
  path : Alignment m xs ys
  realizes : score s path q = value

variable [LinearOrder R]
variable (s : Scoring A B R)

private def better {T : Type*} (val : T → R) (a b : T) := if val a ≤ val b then b else a

private theorem better_value {T : Type*} (val : T → R) (a b : T) :
    val (better val a b) = max (val a) (val b) := by
  by_cases h : val a ≤ val b
  · simp [better, h]
  · simp [better, h, max_eq_left (le_of_not_ge h)]

variable [AddCommMonoid R]

private structure States (m : Bool) (xs : List A) (ys : List B) where
  neutral : Entry s m xs ys .neutral
  leftGap : Entry s m xs ys .leftGap
  rightGap : Entry s m xs ys .rightGap

private def tabulate (f : (q : Boundary) → Entry s m xs ys q) : States s m xs ys :=
  ⟨f .neutral, f .leftGap, f .rightGap⟩

private def stateAt (t : States s m xs ys) : (q : Boundary) → Entry s m xs ys q
  | .neutral => t.neutral
  | .leftGap => t.leftGap
  | .rightGap => t.rightGap

omit [LinearOrder R] in
private theorem stateAt_tabulate (f : (q : Boundary) → Entry s m xs ys q) (q : Boundary) :
    stateAt s (tabulate s f) q = f q := by cases q <;> rfl

private def withRestart (m : Bool) {xs : List A} {ys : List B} {q : Boundary}
    (e : Entry s m xs ys q) : Entry s m xs ys q :=
  if h : m = true then better Entry.value ⟨0, .restart h, rfl⟩ e else e

/-- Local cells include the empty path with score zero. -/
def floorScore (m : Bool) (v : R) : R := if m then max 0 v else v

private theorem restart_value {q : Boundary} {e : Entry s m xs ys q} :
    (withRestart s m e).value = floorScore m e.value := by
  cases m <;> simp [withRestart, floorScore, better_value]

private def goLeft (q : Boundary) (x : A) (e : Entry s m xs ys .leftGap) :
    Entry s m (x :: xs) ys q :=
  ⟨e.value + s.left q x, .left x e.path, congrArg (· + _) e.realizes⟩

private def goRight (q : Boundary) (y : B) (e : Entry s m xs ys .rightGap) :
    Entry s m xs (y :: ys) q :=
  ⟨e.value + s.right q y, .right y e.path, congrArg (· + _) e.realizes⟩

private def goPair (q : Boundary) (x : A) (y : B) (e : Entry s m xs ys .neutral) :
    Entry s m (x :: xs) (y :: ys) q :=
  ⟨e.value + s.subst x y, .pair x y e.path, congrArg (· + _) e.realizes⟩

private def alignmentGrid (m : Bool) : Grid (States s m) where
  zero := tabulate s fun _ => ⟨0, .origin, rfl⟩
  down := fun x _ n => tabulate s fun q => withRestart s m (goLeft s q x n.leftGap)
  across := fun y _ w => tabulate s fun q => withRestart s m (goRight s q y w.rightGap)
  inner := fun x _ y _ d n w => tabulate s fun q => withRestart s m
    (better Entry.value (goPair s q x y d.neutral)
      (better Entry.value (goLeft s q x n.leftGap) (goRight s q y w.rightGap)))

def traceback (m : Bool) (xs : List A) (ys : List B) (q : Boundary) : Entry s m xs ys q :=
  stateAt s (cell (alignmentGrid s m) xs ys) q

def dp (m : Bool) (xs : List A) (ys : List B) (q : Boundary) := (traceback s m xs ys q).value

theorem dp_origin (q : Boundary) : dp s m [] [] q = 0 := by cases q <;> rfl

theorem dp_left_boundary (x : A) (xs : List A) (q : Boundary) :
    dp s m (x :: xs) [] q = floorScore m (dp s m xs [] .leftGap + s.left q x) := by
  cases q <;> exact restart_value s

theorem dp_right_boundary (y : B) (ys : List B) (q : Boundary) :
    dp s m [] (y :: ys) q = floorScore m (dp s m [] ys .rightGap + s.right q y) := by
  cases q <;> exact restart_value s

theorem dp_recurrence (x : A) (xs : List A) (y : B) (ys : List B) (q : Boundary) :
    dp s m (x :: xs) (y :: ys) q = floorScore m
      (max (dp s m xs ys .neutral + s.subst x y)
        (max (dp s m xs (y :: ys) .leftGap + s.left q x)
          (dp s m (x :: xs) ys .rightGap + s.right q y))) := by
  unfold dp traceback
  rw [cell_inner]
  simp only [alignmentGrid, stateAt_tabulate, restart_value, better_value, goPair, goLeft, goRight]
  rfl

private theorem le_floor (z : R) : z ≤ floorScore m z := by
  cases m <;> simp [floorScore]

private theorem local_nonneg (xs : List A) (ys : List B) (q : Boundary) :
    0 ≤ dp s true xs ys q := by
  cases xs <;> cases ys <;> simp [dp_origin, dp_left_boundary, dp_right_boundary,
    dp_recurrence, floorScore]

/-- Bellman's bound holds for every legal path and every boundary state. -/
theorem score_le_dp [IsOrderedAddMonoid R] (p : Alignment m xs ys) (q : Boundary) : score s p q ≤ dp s m xs ys q := by
  induction p generalizing q with
  | origin => simp [score, dp_origin]
  | restart h => subst m; exact local_nonneg s _ _ _
  | pair x y p ih =>
    rw [dp_recurrence]
    exact (add_le_add_left (ih .neutral) _).trans ((le_max_left _ _).trans (le_floor _))
  | @left xs ys x p ih =>
    have h := add_le_add_left (ih .leftGap) (s.left q x)
    cases ys with
    | nil => rw [dp_left_boundary]; exact h.trans (le_floor _)
    | cons y ys =>
      rw [dp_recurrence]
      exact h.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_floor _)))
  | @right xs ys y p ih =>
    have h := add_le_add_left (ih .rightGap) (s.right q y)
    cases xs with
    | nil => rw [dp_right_boundary]; exact h.trans (le_floor _)
    | cons x xs =>
      rw [dp_recurrence]
      exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_floor _)))

theorem traceback_attains (q : Boundary) :
    score s (traceback s m xs ys q).path q = dp s m xs ys q := (traceback s m xs ys q).realizes

theorem needlemanWunsch_optimal [IsOrderedAddMonoid R] (xs : List A) (ys : List B) (q : Boundary) :
    IsGreatest (Set.range (fun p : Alignment false xs ys => score s p q)) (dp s false xs ys q) :=
  ⟨⟨_, traceback_attains s q⟩, fun _ ⟨p, hp⟩ => hp ▸ score_le_dp s p q⟩

theorem smithWaterman_endpoint_optimal [IsOrderedAddMonoid R] (xs : List A) (ys : List B) (q : Boundary) :
    IsGreatest (Set.range (fun p : Alignment true xs ys => score s p q)) (dp s true xs ys q) :=
  ⟨⟨_, traceback_attains s q⟩, fun _ ⟨p, hp⟩ => hp ▸ score_le_dp s p q⟩

/-- A local traceback consumes one unbroken piece ending at each current prefix. -/
structure Fragment (xs : List A) (ys : List B) where
  spanX : List A
  spanY : List B
  olderX : List A
  olderY : List B
  splitX : xs = spanX ++ olderX
  splitY : ys = spanY ++ olderY
  path : Alignment false spanX spanY

def fragment : {xs : List A} → {ys : List B} → Alignment true xs ys → Fragment xs ys
  | _, _, .origin => ⟨[], [], [], [], rfl, rfl, .origin⟩
  | xs, ys, .restart _ => ⟨[], [], xs, ys, rfl, rfl, .origin⟩
  | _, _, .pair x y p =>
    let f := fragment p
    ⟨x :: f.spanX, y :: f.spanY, _, _, congrArg (x :: ·) f.splitX,
      congrArg (y :: ·) f.splitY, .pair x y f.path⟩
  | _, _, .left x p =>
    let f := fragment p
    ⟨x :: f.spanX, _, _, _, congrArg (x :: ·) f.splitX, f.splitY, .left x f.path⟩
  | _, _, .right y p =>
    let f := fragment p
    ⟨_, y :: f.spanY, _, _, f.splitX, congrArg (y :: ·) f.splitY, .right y f.path⟩

omit [LinearOrder R] in
theorem fragment_score (p : Alignment true xs ys) (q : Boundary) :
    score s (fragment p).path q = score s p q := by
  induction p generalizing q <;> simp_all [fragment, score]

/-- Embed a complete alignment at the chosen older endpoints. -/
def attachOlder (tx : List A) (ty : List B) :
    {xs : List A} → {ys : List B} → Alignment false xs ys → Alignment true (xs ++ tx) (ys ++ ty)
  | _, _, .origin => .restart rfl
  | _, _, .restart h => nomatch h
  | _, _, .pair x y p => .pair x y (attachOlder tx ty p)
  | _, _, .left x p => .left x (attachOlder tx ty p)
  | _, _, .right y p => .right y (attachOlder tx ty p)

omit [LinearOrder R] in
theorem attachOlder_score (p : Alignment false xs ys) (tx : List A) (ty : List B) (q : Boundary) :
    score s (attachOlder tx ty p) q = score s p q := by
  induction p generalizing q <;> first | contradiction | simp_all [attachOlder, score]

/-- A local result records both endpoints and a traceback to both starts.
Together with fragment.splitX and fragment.splitY these are two interval cuts. -/
structure Located (s : Scoring A B R) [AddMonoid R] (xs : List A) (ys : List B) where
  newerX : List A
  newerY : List B
  endX : List A
  endY : List B
  splitX : xs = newerX ++ endX
  splitY : ys = newerY ++ endY
  entry : Entry s true endX endY .neutral

private def locatedHere (e : Entry s true xs ys .neutral) : Located s xs ys :=
  ⟨[], [], xs, ys, rfl, rfl, e⟩

private def skipX (x : A) (w : Located s xs ys) : Located s (x :: xs) ys :=
  ⟨x :: w.newerX, _, _, _, congrArg (x :: ·) w.splitX, w.splitY, w.entry⟩

private def skipY (y : B) (w : Located s xs ys) : Located s xs (y :: ys) :=
  ⟨_, y :: w.newerY, _, _, w.splitX, congrArg (y :: ·) w.splitY, w.entry⟩

def Located.value (w : Located s xs ys) := w.entry.value

private structure LocalCell (xs : List A) (ys : List B) where
  states : States s true xs ys
  correct : states = cell (alignmentGrid s true) xs ys
  winner : Located s xs ys

private theorem cell_down {F : List A → List B → Type w} (g : Grid F) (x : A) (xs : List A) :
    cell g (x :: xs) [] = g.down x xs (cell g xs []) := rfl

private theorem cell_across {F : List A → List B → Type w} (g : Grid F) (y : B) (ys : List B) :
    cell g [] (y :: ys) = g.across y ys (cell g [] ys) := rfl

private def localGrid : Grid (LocalCell s) where
  zero := ⟨(alignmentGrid s true).zero, rfl, locatedHere s (alignmentGrid s true).zero.neutral⟩
  down x xs n :=
    let states := (alignmentGrid s true).down x xs n.states
    ⟨states, by dsimp only [states]; rw [n.correct]; rfl,
      better (Located.value s) (locatedHere s states.neutral) (skipX s x n.winner)⟩
  across y ys w :=
    let states := (alignmentGrid s true).across y ys w.states
    ⟨states, by dsimp only [states]; rw [w.correct]; rfl,
      better (Located.value s) (locatedHere s states.neutral) (skipY s y w.winner)⟩
  inner x xs y ys d n w :=
    let states := (alignmentGrid s true).inner x xs y ys d.states n.states w.states
    ⟨states, by
      dsimp only [states]
      rw [d.correct, n.correct, w.correct]
      exact (cell_inner (alignmentGrid s true) x xs y ys).symm,
      better (Located.value s) (locatedHere s states.neutral)
        (better (Located.value s) (skipX s x n.winner) (skipY s y w.winner))⟩

def localTraceback (xs : List A) (ys : List B) := (cell (localGrid s) xs ys).winner

def smithWaterman (xs : List A) (ys : List B) := (localTraceback s xs ys).value s

private theorem local_zero : smithWaterman s [] [] = dp s true [] [] .neutral := rfl

private theorem local_down (x : A) (xs : List A) :
    smithWaterman s (x :: xs) [] = max (dp s true (x :: xs) [] .neutral) (smithWaterman s xs []) := by
  unfold smithWaterman localTraceback
  rw [cell_down]
  change Located.value s (better _ _ _) = _
  rw [better_value (Located.value s)]
  simp only [Located.value, locatedHere, skipX, LocalCell.correct]
  rfl

private theorem local_across (y : B) (ys : List B) :
    smithWaterman s [] (y :: ys) = max (dp s true [] (y :: ys) .neutral) (smithWaterman s [] ys) := by
  unfold smithWaterman localTraceback
  rw [cell_across]
  change Located.value s (better _ _ _) = _
  rw [better_value (Located.value s)]
  simp only [Located.value, locatedHere, skipY, LocalCell.correct]
  rfl

private theorem local_inner (x : A) (xs : List A) (y : B) (ys : List B) :
    smithWaterman s (x :: xs) (y :: ys) = max (dp s true (x :: xs) (y :: ys) .neutral)
      (max (smithWaterman s xs (y :: ys)) (smithWaterman s (x :: xs) ys)) := by
  unfold smithWaterman localTraceback
  rw [cell_inner]
  change Located.value s (better _ _ _) = _
  simp only [better_value (Located.value s)]
  simp only [Located.value, locatedHere, skipX, skipY, LocalCell.correct]
  unfold dp traceback
  rw [cell_inner]
  rfl

private theorem endpoint_le_region (nx : List A) (ny : List B) (ex : List A) (ey : List B) :
    dp s true ex ey .neutral ≤ smithWaterman s (nx ++ ex) (ny ++ ey) := by
  have atEnd (as : List A) (bs : List B) : dp s true as bs .neutral ≤ smithWaterman s as bs := by
    cases as <;> cases bs <;> simp [local_zero, local_down, local_across, local_inner]
  have right (as : List A) (b : B) (bs : List B) :
      smithWaterman s as bs ≤ smithWaterman s as (b :: bs) := by
    cases as with
    | nil => rw [local_across]; exact le_max_right _ _
    | cons a as => rw [local_inner]; exact (le_max_right _ _).trans (le_max_right _ _)
  have left (a : A) (as : List A) (bs : List B) :
      smithWaterman s as bs ≤ smithWaterman s (a :: as) bs := by
    cases bs with
    | nil => rw [local_down]; exact le_max_right _ _
    | cons b bs => rw [local_inner]; exact (le_max_left _ _).trans (le_max_right _ _)
  induction nx with
  | nil =>
    induction ny with
    | nil => exact atEnd ex ey
    | cons b ny ih => exact ih.trans (right _ _ _)
  | cons a nx ih => exact ih.trans (left _ _ _)

/-- Possible scores of global alignments of two contiguous pieces, including empty pieces. -/
def SegmentScore (xs : List A) (ys : List B) (z : R) : Prop :=
  ∃ nx ny ax ay tx ty, xs = nx ++ (ax ++ tx) ∧ ys = ny ++ (ay ++ ty) ∧
    ∃ p : Alignment false ax ay, score s p .neutral = z

theorem localTraceback_attains (xs : List A) (ys : List B) :
    SegmentScore s xs ys (smithWaterman s xs ys) := by
  let w := localTraceback s xs ys
  let f := fragment w.entry.path
  exact ⟨w.newerX, w.newerY, f.spanX, f.spanY, f.olderX, f.olderY,
    w.splitX.trans (congrArg (w.newerX ++ ·) f.splitX),
    w.splitY.trans (congrArg (w.newerY ++ ·) f.splitY), f.path,
    (fragment_score s w.entry.path .neutral).trans w.entry.realizes⟩

theorem smithWaterman_optimal [IsOrderedAddMonoid R] (xs : List A) (ys : List B) :
    IsGreatest {z | SegmentScore s xs ys z} (smithWaterman s xs ys) := by
  refine ⟨localTraceback_attains s xs ys, ?_⟩
  rintro z ⟨nx, ny, ax, ay, tx, ty, rfl, rfl, p, rfl⟩
  rw [← attachOlder_score s p tx ty .neutral]
  exact (score_le_dp s _ _).trans (endpoint_le_region s nx ny _ _)

/-- Adjoin a block of newer columns to an existing traceback. -/
def appendPath {ax : List A} {ay : List B} (p : Alignment false ax ay)
    (tail : Alignment m xs ys) : Alignment m (ax ++ xs) (ay ++ ys) :=
  match p with
  | .origin => tail
  | .restart h => nomatch h
  | .pair x y t => .pair x y (appendPath t tail)
  | .left x t => .left x (appendPath t tail)
  | .right y t => .right y (appendPath t tail)

/-- Boundary passed from this block to the older prefix. -/
def olderBoundary : {ax : List A} → {ay : List B} → Alignment false ax ay → Boundary → Boundary
  | _, _, .origin, q => q
  | _, _, .restart h, _ => nomatch h
  | _, _, .pair _ _ t, _ => olderBoundary t .neutral
  | _, _, .left _ t, _ => olderBoundary t .leftGap
  | _, _, .right _ t, _ => olderBoundary t .rightGap

omit [LinearOrder R] in
/-- At a fixed boundary the entire newer block contributes the same additive
offset for every possible predecessor. This is Bellman's decomposition. -/
theorem bellman_decomposition {ax : List A} {ay : List B} (p : Alignment false ax ay)
    (tail : Alignment m xs ys) (q : Boundary) :
    score s (appendPath p tail) q = score s tail (olderBoundary p q) + score s p q := by
  induction p generalizing q <;> first | contradiction | simp_all [appendPath, olderBoundary, score, add_assoc]

/-- A single unit-cost edit in its actual left and right sequence context. -/
inductive UnitEdit : List A → List A → Prop where
  | insert (pre post : List A) (x : A) : UnitEdit (pre ++ post) (pre ++ x :: post)
  | delete (pre post : List A) (x : A) : UnitEdit (pre ++ x :: post) (pre ++ post)
  | replace (pre post : List A) (x y : A) : UnitEdit (pre ++ x :: post) (pre ++ y :: post)

/-- The index counts the number of single-residue operations in the script. -/
inductive EditScript : List A → List A → Nat → Prop where
  | done (xs : List A) : EditScript xs xs 0
  | more {xs mid ys : List A} {n : Nat} : UnitEdit xs mid → EditScript mid ys n →
      EditScript xs ys (n + 1)

private theorem joinScripts {xs ys zs : List A} {n k : Nat}
    (h : EditScript xs ys n) (t : EditScript ys zs k) : EditScript xs zs (n + k) := by
  induction h with
  | done => simpa using t
  | more e _ ih => simpa [Nat.succ_add] using EditScript.more e (ih t)

private theorem hasScript (xs ys : List A) : ∃ n, EditScript xs ys n := by
  have del (as : List A) : EditScript as [] as.length := by
    induction as with
    | nil => exact .done []
    | cons x as ih => exact .more (.delete [] as x) ih
  have ins (bs : List A) : EditScript [] bs bs.length := by
    induction bs with
    | nil => exact .done []
    | cons y bs ih => exact joinScripts ih (.more (.insert [] bs y) (.done _))
  exact ⟨_, joinScripts (del xs) (ins ys)⟩

/-- Levenshtein distance is the least number of insertions, deletions and substitutions. -/
noncomputable def editDistance (xs ys : List A) : Nat := by
  classical
  exact Nat.find (hasScript xs ys)

theorem editDistance_isLeast (xs ys : List A) :
    IsLeast {n | EditScript xs ys n} (editDistance xs ys) := by
  classical
  exact ⟨Nat.find_spec (hasScript xs ys), fun _ h => Nat.find_min' (hasScript xs ys) h⟩

theorem editDistance_triangle (xs ys zs : List A) :
    editDistance xs zs ≤ editDistance xs ys + editDistance ys zs :=
  (editDistance_isLeast xs zs).2 (joinScripts (editDistance_isLeast xs ys).1 (editDistance_isLeast ys zs).1)

/-- Standard penalty convention. Optimality itself also permits positive gap scores. -/
structure ModelAssumptions (A : Type u) (B : Type v) (R : Type w) [Zero R] [LE R] where
  scoring : Scoring A B R
  openLeft_nonpos : ∀ x, scoring.openLeft x ≤ 0
  extendLeft_nonpos : ∀ x, scoring.extendLeft x ≤ 0
  openRight_nonpos : ∀ y, scoring.openRight y ≤ 0
  extendRight_nonpos : ∀ y, scoring.extendRight y ≤ 0

/-- With nonpositive openings and extensions both local axes are zero; the global
and local tracebacks attain the respective optima for these model parameters. -/
theorem modelAssumptions_bridge [IsOrderedAddMonoid R] (h : ModelAssumptions A B R)
    (xs : List A) (ys : List B) :
    (∀ q, dp h.scoring true xs [] q = 0 ∧ dp h.scoring true [] ys q = 0) ∧
    IsGreatest (Set.range (fun p : Alignment false xs ys => score h.scoring p .neutral))
      (dp h.scoring false xs ys .neutral) ∧
    IsGreatest {z | SegmentScore h.scoring xs ys z} (smithWaterman h.scoring xs ys) := by
  refine ⟨?_, needlemanWunsch_optimal _ _ _ _, smithWaterman_optimal _ _ _⟩
  intro q
  constructor
  · induction xs generalizing q with
    | nil => exact dp_origin _ _
    | cons x xs ih =>
      rw [dp_left_boundary, ih, zero_add]
      apply max_eq_left
      cases q <;> first | exact h.openLeft_nonpos x | exact h.extendLeft_nonpos x
  · induction ys generalizing q with
    | nil => exact dp_origin _ _
    | cons y ys ih =>
      rw [dp_right_boundary, ih, zero_add]
      apply max_eq_left
      cases q <;> first | exact h.openRight_nonpos y | exact h.extendRight_nonpos y

theorem modelAssumptions_nonempty : Nonempty (ModelAssumptions Bool Bool Int) := by
  let scoring : Scoring Bool Bool Int :=
    ⟨fun x y => if x = y then 1 else -1, fun _ => -2, fun _ => -1,
      fun _ => -2, fun _ => -1⟩
  exact ⟨⟨scoring, fun _ => (by decide : (-2 : Int) ≤ 0), fun _ => (by decide : (-1 : Int) ≤ 0),
    fun _ => (by decide : (-2 : Int) ≤ 0), fun _ => (by decide : (-1 : Int) ≤ 0)⟩⟩

end ChemPaperLib.Biochemistry.SequenceAlignmentOptimality

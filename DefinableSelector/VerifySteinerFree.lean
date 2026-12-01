import DefinableSelector.DesignSelector

/-!
# `Qsel` does not use the Steiner point

A breadth-first search through the values of definitions, starting at a root. It enters every
definition the root's value mentions (including predicates such as the classes `Sand` and
`StepReg`, and the arguments of `Classical.choose`), but not the values of theorems, since proofs
do not affect what a definition computes. Inductive types, constructors and axioms have no value
to enter.

The check fails the build if `steinerPoint` or `MeasureTheory.integral` is reachable from
`DesignSelector.Qsel`, or if the step selector, the design point or the min–max widths are not. As
a control, `steinerPoint` must be reachable from `LevelSelector.Tsel`.
-/

open Lean

namespace DefinableSelector
namespace VerifySteinerFree

/-- The chain of definitions from `root` to `target` through definition values, if one exists. -/
def defPath (env : Environment) (root target : Name) : Option (List Name) := Id.run do
  let mut parent : Std.HashMap Name Name := {}
  let mut seen : NameSet := NameSet.empty.insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  let mut found := false
  while i < queue.size && !found do
    let n := queue[i]!
    i := i + 1
    if n == target then
      found := true
    else
      match env.find? n with
      | some (.defnInfo d) =>
        for c in d.value.getUsedConstants do
          if !seen.contains c then
            seen := seen.insert c
            parent := parent.insert c n
            queue := queue.push c
      | _ => pure ()
  if !found then return none
  let mut path : List Name := [target]
  let mut cur := target
  let mut fuel := queue.size
  while cur != root && fuel > 0 do
    cur := parent.getD cur root
    path := cur :: path
    fuel := fuel - 1
  return some path

/-- The number of definitions reachable from `root` through definition values. -/
def defCount (env : Environment) (root : Name) : Nat := Id.run do
  let mut seen : NameSet := NameSet.empty.insert root
  let mut queue : Array Name := #[root]
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    match env.find? n with
    | some (.defnInfo d) =>
      for c in d.value.getUsedConstants do
        if !seen.contains c then
          seen := seen.insert c
          queue := queue.push c
    | _ => pure ()
  return queue.size

#eval show MetaM Unit from do
  let env ← getEnv
  let st := ``DefinableSelector.GaussianSteiner.steinerPoint
  match defPath env ``DefinableSelector.LevelSelector.Tsel st with
  | some p => logInfo m!"control: Tsel reaches steinerPoint via {p}"
  | none => throwError "control failed: steinerPoint not found from Tsel"
  let q := ``DefinableSelector.DesignSelector.Qsel
  -- the traversal enters the steps, the design points and the widths
  for t in [``DefinableSelector.GapRecursion.stepSel,
      ``DefinableSelector.RationalDesigns.RationalDesign.eval,
      ``DefinableSelector.MinMaxWidth.rhoW] do
    if (defPath env q t).isNone then throwError m!"traversal does not reach {t}"
  -- no Steiner point and no integral
  for t in [st, ``MeasureTheory.integral] do
    match defPath env q t with
    | some p => throwError m!"Qsel reaches {t} via {p}"
    | none => pure ()
  logInfo m!"Qsel: steinerPoint and MeasureTheory.integral are not reachable from the \
    {defCount env q} constants reached through definition values"

end VerifySteinerFree
end DefinableSelector

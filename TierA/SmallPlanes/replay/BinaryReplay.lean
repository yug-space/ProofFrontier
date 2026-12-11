/-
The dense clause ID translation follows LRAT-Catcher’s Normalize.renumber.
https://github.com/leansolving/lrat-catcher/blob/cbc980a934cfcfbd942462c7b6db2e88750e4874/Normalize.lean

MIT License

Copyright (c) 2026 Stefan Szeider

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import LRATCatcher.Stream
import Std.Tactic.BVDecide.LRAT.Parser

open Std.Tactic.BVDecide.LRAT

-- Std appends added clauses at consecutive positions. DRAT-trim can leave gaps
-- in its clause IDs. Translate the proof's hints and deletions before checking.
-- This is the numbering convention of LRAT-Catcher's Normalize.renumber.
private def denseAction (ids : Std.HashMap Nat Nat) (base next : Nat) (a : IntAction) :
    Option Nat × IntAction :=
  let hint := fun i => if i ≤ base then i else ids.getD i i
  match a with
  | .addEmpty id hints => (some id, .addEmpty next (hints.map hint))
  | .addRup id clause hints => (some id, .addRup next clause (hints.map hint))
  | .addRat id clause pivot rup rat =>
    (some id, .addRat next clause pivot (rup.map hint)
      (rat.map fun (i, hs) => (hint i, hs.map hint)))
  | .del removals =>
    (none, .del (removals.filterMap fun i => if i ≤ base then some i else ids.get? i))

def main (args : List String) : IO UInt32 := do
  let [formulaPath, proofPath] := args
    | throw <| IO.userError "expected a DIMACS formula and binary LRAT certificate"
  let cnf := LRATCatcher.parseDimacs (← IO.FS.readFile formulaPath)
  let base := cnf.clauses.size
  let mut formula := Internal.CNF.convertLRAT cnf
  let data ← IO.FS.readBinFile proofPath
  let mut input := data.iter
  let mut ids : Std.HashMap Nat Nat := {}
  let mut next := base + 1
  let mut count := 0
  let mut chunk : Array IntAction := #[]
  while input.hasNext do
    let .success rest action := Parser.Binary.parseAction input
      | throw <| IO.userError s!"invalid LRAT action at byte {input.pos}"
    input := rest
    let (id, dense) := denseAction ids base next action
    if let some i := id then
      ids := ids.insert i next
      next := next + 1
    count := count + 1
    chunk := chunk.push dense
    if chunk.size < 8192 && input.hasNext then continue
    match LRATCatcher.runChunk formula chunk 0 with
    | some (.more updated) =>
      formula := updated
      chunk := #[]
    | some .refuted =>
      unless !input.hasNext do
        throw <| IO.userError "trailing data after the refutation"
      IO.println s!"Verified {count} LRAT actions for {base} input clauses."
      return 0
    | none => throw <| IO.userError s!"rejected LRAT block ending at action {count}"
  throw <| IO.userError "certificate ended before a refutation"

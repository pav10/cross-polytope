import CrossPolytope.D1S15Data

/-!
# `lake exe boxrun15 K FILE`: the run fact of stratum 15 in compiled Lean

Parses the bisection tree `FILE` (one tag per line, written by `scripts/lean_s15_data.py --write`) and evaluates
`BoxSearch.run (p15 K) (lo15 K) (hi15 K) T`.  `true` exhibits the witness `T` of the Steps field `run15`; the
parser is not trusted (any parsed list is a witness).  Prints the number of tags and leaves.
`--control` (third argument): the negative control at the threshold `6 · 0.9`, which must print `run false`.
-/

open BoxSearch BoxSearch.S15

def ints (ws : List String) : List Int := ws.map String.toInt!

def pairs : List Int → List (Nat × Int)
  | i :: l :: r => (i.toNat, l) :: pairs r
  | _ => []

def parseTag (s : String) : Option Tag :=
  match s.splitOn " " |>.filter (· ≠ "") with
  | ["cut", j] => some (.cut j.toNat!)
  | ["c1", i] => some (.c1 i.toNat!)
  | ["c2", b] => some (.c2 (b == "1"))
  | ["c3s", i] => some (.c3s i.toNat!)
  | "c4" :: r => some (.c4 (pairs (ints r)))
  | "c5" :: b :: m :: n :: r =>
    let xs := ints r
    some (.c5 (b == "1") m.toInt! (xs.take n.toNat!) (pairs (xs.drop n.toNat!)))
  | _ => none

def main (args : List String) : IO UInt32 := do
  let k := (args.getD 0 "0").toNat!
  let some kk := (if h : k < 5 then some (⟨k, h⟩ : Fin 5) else none) | IO.println "K must be < 5"; return 2
  let txt ← IO.FS.readFile (args.getD 1 s!"../results/lean_s15/tree15_{k}.txt")
  let lines := (txt.splitOn "\n").filter (· ≠ "")
  let tags := lines.filterMap parseTag
  if tags.length != lines.length then IO.println "parse error"; return 2
  let leaves := (tags.filter fun t => match t with | .cut _ => false | _ => true).length
  -- negative control: the threshold `S⁴ · 6 · 0.9 = S⁴ · 27/5` in place of `S⁴ · 243/50` must make it fail
  let p := if args.contains "--control" then { p15 kk with th := 960 ^ 4 * 27 / 5 } else p15 kk
  let ok := run p (lo15 kk) (hi15 kk) tags
  IO.println s!"stratum 15 problem {k}: tags {tags.length} leaves {leaves} run {ok}{if args.contains "--control" then " (control)" else ""}"
  return if ok then 0 else 1

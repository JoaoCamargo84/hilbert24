import ProofsWithoutSyntax.LKStarUnitEProgram

/-! The reader for scripts/classical_propositional/check_g7e_program.py. Every line of the input file
is a plan in postfix notation. It begins with 1 if later duplicates are
removed at the start and after every cut. Then come stored proofs, and a cut
with the switches of its strategy and its two roots takes the last two
results. The result and its weak form are printed in the same notation. -/

open PWS.LKStar.Units PWS.LKStar.Units.Structural.Program

deriving instance Hashable for Name

def words (s : String) : List String := (s.splitOn " ").filter (· ≠ "")

partial def readFormula : List String → Option (Formula × List String)
  | "T" :: l => some (.top,l)
  | "F" :: l => some (.bot,l)
  | "&" :: l => do
    let (A,l) ← readFormula l
    let (B,l) ← readFormula l
    return (.conj A B,l)
  | "|" :: l => do
    let (A,l) ← readFormula l
    let (B,l) ← readFormula l
    return (.disj A B,l)
  | s :: l => do
    let n ← s.toInt?
    return (.lit n.natAbs (n < 0),l)
  | [] => none

/-- A vertex is written name:root:path:mate. An edge is a pair of names. -/
def readSheet (s : String) : Option Sheet := do
  let [a,b,c] := s.splitOn ";" | none
  let seq ← (a.splitOn ",").mapM fun f => (readFormula (words f)).map Prod.fst
  let vs ← (words b).mapM fun w => do
    let [n,z,p,m] := w.splitOn ":" | none
    return (← n.toNat?,((← z.toNat?,p.toList.map (· == '1')) : Place),m.toNat?)
  let es ← (words c).mapM fun w => do
    let [x,y] := w.splitOn "-" | none
    return (← x.toNat?,← y.toNat?)
  let find (n : ℕ) := vs.find? fun v => v.1 == n
  let site : Name → Place
    | .base n => ((find n).map fun v => v.2.1).getD (0,[])
    | _ => (0,[])
  let mate : Name → Option Name
    | .base n => ((find n).bind fun v => v.2.2).map Name.base
    | _ => none
  let adj : Name → Name → Bool
    | .base x,.base y => es.contains (x,y) || es.contains (y,x)
    | _,_ => false
  return ⟨seq,vs.map fun v => Name.base v.1,site,mate,adj⟩

/-- One item of a line. A proof is put on the stack, and a cut takes the two
plans on top of it. -/
def readItem (d : Bool) (stack : List Plan) (s : String) : Option (List Plan) :=
  match words s,stack with
  | ["cut",c,r,i,j],b :: a :: l => do
    return .cut d (standard (c == "1") (r == "1")) a (← i.toNat?) b (← j.toNat?) :: l
  | "cut" :: _,_ => none
  | _,l => do return .proof d (← readSheet s) :: l

/-- The same stored proof with its data in tables. -/
def table (g : Sheet) : Sheet :=
  let site := Std.HashMap.ofList (g.vs.map fun u => (u,g.site u))
  let mate := Std.HashMap.ofList (g.vs.filterMap fun u => (g.mate u).map fun v => (u,v))
  let adj := Std.HashSet.ofList (g.vs.flatMap fun u => (g.vs.filter (g.adj u)).map fun v => (u,v))
  ⟨g.seq,g.vs,fun u => site.getD u (0,[]),fun u => mate[u]?,fun u v => adj.contains (u,v)⟩

/-- This is `Plan.run`, but every result is written into tables, as in the
Python program. Otherwise a result is a function which calls all earlier
ones, and several cuts take too long. A single cut is run directly. -/
def execute (n : ℕ) : Plan → Option Sheet
  | .proof d x => some (table (x.next d))
  | .cut false σ (.proof false x) i (.proof false y) j => run σ n (.cut x i y j)
  | .cut d σ a i b j => do
    let x ← execute n a
    let y ← execute n b
    return table ((table (← run σ n (.cut x i y j))).next d)

def showFormula : Formula → String
  | .lit a s => if s then s!"-{a}" else s!"{a}"
  | .top => "T"
  | .bot => "F"
  | .conj A B => s!"& {showFormula A} {showFormula B}"
  | .disj A B => s!"| {showFormula A} {showFormula B}"

def showName : Name → String
  | .base n => s!"{n}"
  | .side b u => (if b then "r" else "l") ++ showName u
  | .old u => "o" ++ showName u
  | .new h u => s!"n({showName h},{showName u})"

/-- The edges of a result are pairs of positions in the storage order. -/
def showSheet (g : Sheet) : String :=
  let vs := g.vs.map fun v =>
    let path := String.join ((g.site v).2.map fun b => if b then "1" else "0")
    s!"{showName v}:{(g.site v).1}:{path}:{((g.mate v).map showName).getD ""}"
  let ns := g.vs.zipIdx
  let es := ns.flatMap fun (u,i) => ns.filterMap fun (v,j) =>
    if i < j && g.adj u v then some s!"{i}-{j}" else none
  ",".intercalate (g.seq.map showFormula) ++ ";" ++ " ".intercalate vs ++ ";" ++
    " ".intercalate es

def main (args : List String) : IO UInt32 := do
  let some file := args.head? | IO.eprintln "no input file"; return 1
  let out ← IO.getStdout
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let d :: items := line.splitOn "#" | IO.eprintln s!"not a line: {line}"; return 1
    let some [p] := items.foldlM (readItem (d == "1")) [] |
      IO.eprintln s!"not a plan: {line}"; return 1
    out.putStrLn <| match execute 200 p with
      | some z => showSheet z ++ "#" ++ showSheet z.collapse
      | none => "none"
  return 0

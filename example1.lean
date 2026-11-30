import LDatalog

datalog {

/-- The edges of a graph. -/
relation edge(x : String, y : String).
/-- Paths in the graph: the transitive closure of `edge`. -/
relation path(x : String, y : String).

r1: path(x, y) :- edge(x, y).
r2: path(x, z) :- path(x, y), edge(y, z).
f1: edge("a", "b").
f2: edge("b", "c").
f3: edge("b", "d").

q0: path("a", "c")?
q1: path("b", m?)?
-- failing q2: path("c", "d")?
}

-- the relations are inductive predicates, with one constructor per fact or rule
/--
info: inductive path : String → String → Prop
number of parameters: 1
constructors:
path.r1 : ∀ {x y : String}, edge x y → path x y
path.r2 : ∀ {x y z : String}, path x y → edge y z → path x z
-/
#guard_msgs in
#print path

/--
info: theorem q0 : path "a" "c" :=
path.r2 (path.r1 edge.f1) edge.f2
-/
#guard_msgs in
#print q0

/--
info: theorem q1 : path "b" "c" :=
path.r1 edge.f2
-/
#guard_msgs in
#print q1

-- the least relation: `path "c" "d"` does not hold, by induction
theorem not_path_c : ∀ y, ¬ path "c" y := by
  intro y h
  generalize hx : "c" = x at h
  induction h with
  | r1 e => cases e <;> simp_all
  | r2 _ e ih => cases e <;> simp_all

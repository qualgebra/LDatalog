import LDatalog

inductive edge: String → String → Prop
inductive path: String → String → Prop

datalog {

r1: path(x,y) :- edge(x,y).
r2: path(x,z) :- path(x,y), edge(y,z).
f1: edge("a", "b").
f2: edge("b", "c").
f3: edge("b", "d").

q0: path("a", "c")?
q1: path("b", m?)?
-- failing q2: path("c", "d")?
}

/--
info:
theorem q0 : path "a" "c" :=
r2 (r1 f1) f2
-/
#guard_msgs in
#print q0

/--
info:
theorem q1 : path "b" "c" :=
r1 f2
-/
#guard_msgs in
#print q1

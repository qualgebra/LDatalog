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
--q2: path("c", "d")? --failing
}

#print q0
#print q1
--#print q2 --failing

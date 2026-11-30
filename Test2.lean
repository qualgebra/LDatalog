import LDatalog

inductive Y: String → String → Prop

set_option pp.rawOnError true
datalog {

f1: Y("a", "b").
f2: Y("b", "c").
r1: Y(x,z) :- Y(x,y), Y(y,z).
q: Y("a",m)?

}

--theorem q' : Y "a" v? := by
--  solve_by_elim [r1, f2, f1]

#print q

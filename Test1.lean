import LDatalog

inductive Y: String → String → Prop

set_option pp.rawOnError true
datalog {

f1: Y("a", "b").
f2: Y("b", "c").
r1: Y(x,z) :- Y(x,y), Y(y,z).
q: Y("a","c")?

}

#print q

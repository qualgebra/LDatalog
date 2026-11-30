import LDatalog

datalog {

relation Y(x : String, y : String).

f1: Y("a", "b").
f2: Y("b", "c").
r1: Y(x,z) :- Y(x,y), Y(y,z).
q: Y("a","c")?

}

#print q

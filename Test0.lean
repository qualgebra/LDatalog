import LDatalog

-- testing

datalog {

relation X(x : Nat, s : String, y : Nat).

X(3,"hello",v).
X(7,"world", 9).

X(x,b,c) :- X(a,b,c), X(x,b,c).

}

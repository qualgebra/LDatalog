import LDatalog

-- testing

inductive X: Nat → String → Nat → Prop
| a (x y:Nat) (z: String): X x z y

datalog {

X(3,"hello",v).
X(7,"world", 9).

X(x,b,c) :- X(a,b,c), X(x,b,c).

}

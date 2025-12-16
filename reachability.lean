inductive edge: String → String → Prop
| f₁: edge "a" "b"
| f₂: edge "b" "c"
| f₃: edge "b" "d"

inductive path: String → String → Prop
| r₁: edge x y → path x y
| r₂: path x y → edge y z → path x z

theorem th₁: path "a" "d" := path.r₂ (path.r₁ edge.f₁) edge.f₃

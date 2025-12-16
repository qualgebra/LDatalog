import Mathlib
import LDatalog

abbrev CT := ℤ

-- rectangle: name, x1, y1, x2, y2
structure Rect where
  x₁: CT
  y₁: CT
  x₂: CT
  y₂: CT

inductive intersect: Rect → Rect → Prop

@[reducible]
def rect₁ := Rect.mk 100 100 400 400

@[reducible]
def rect₂ := Rect.mk 200 200 500 500

@[reducible]
def rect₃ := Rect.mk 50 50 90 90

datalog {

r1: intersect(r₁, r₂) :- (r₁.x₁ ≤ r₂.x₁), (r₂.x₁ ≤ r₁.x₂), (r₂.y₁ ≥ r₁.y₁), (r₂.y₁ ≤ r₁.y₂).
r2: intersect(r₁, r₂) :- (r₂.x₁ ≥ r₁.x₁), (r₂.x₁ ≤ r₁.x₂), (r₂.y₂ ≥ r₁.y₁), (r₂.y₂ ≤ r₁.y₂).
r3: intersect(r₁, r₂) :- (r₂.x₂ ≥ r₁.x₁), (r₂.x₂ ≤ r₁.x₁), (r₂.y₁ ≥ r₁.y₁), (r₂.y₁ ≤ r₁.y₂).
r4: intersect(r₁, r₂) :- (r₂.x₂ ≥ r₁.x₁), (r₂.x₂ ≤ r₁.x₁), (r₂.y₂ ≥ r₁.y₁), (r₂.y₂ ≤ r₁.y₂).

q0: intersect(rect₁, rect₂)?
--q1: intersect(rect₁, rect₃)? -- failure
}

#print q0
--#print q1 -- failure

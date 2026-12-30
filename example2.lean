module

import LDatalog
import Mathlib
import ProofWidgets.Data.Svg
import ProofWidgets.Component.HtmlDisplay

open ProofWidgets Svg

-- rectangle: x1, y1, x2, y2
structure Rect where
  x₁: ℤ
  y₁: ℤ
  x₂: ℤ
  y₂: ℤ

-- `meta`: also evaluated at compile time, by `#html` below
meta def rect₁ := Rect.mk 50 50 400 100

meta def rect₂ := Rect.mk 75 25 125 300

meta def rect₃ := Rect.mk 150 80 425 200

datalog {

/-- Two rectangles intersect. -/
relation intersect(r : Rect, s : Rect).

overlap: intersect(r₁, r₂) :- (r₂.y₂ ≥ r₁.y₁), (r₂.y₁ ≤ r₁.y₂), (r₂.x₂ ≥ r₁.x₁), (r₂.x₁ ≤ r₁.x₂).

q0: intersect(rect₁, rect₂)?
q1: intersect(rect₁, rect₃)?
-- failure q2: intersect(rect₂, rect₃)?
}

/--
info: theorem q0 : intersect rect₁ rect₂ :=
intersect.overlap (Int.NonNeg.mk (300 - Nat.succ 49)) (Int.NonNeg.mk (100 - Nat.succ 24))
  (Int.NonNeg.mk (125 - Nat.succ 49)) (Int.NonNeg.mk (400 - Nat.succ 74))
-/
#guard_msgs in
#print q0

/--
info: theorem q1 : intersect rect₁ rect₃ :=
intersect.overlap (Int.NonNeg.mk (200 - Nat.succ 49)) (Int.NonNeg.mk (100 - Nat.succ 79))
  (Int.NonNeg.mk (425 - Nat.succ 49)) (Int.NonNeg.mk (400 - Nat.succ 149))
-/
#guard_msgs in
#print q1

/-
  using a Lean widget to plot the rectangles in this example
-/
meta section

private def frame : Frame where
  xmin   := 0
  ymin   := 0
  xSize  := 500
  width  := 500
  height := 325

def frRect := Rect.mk 0 0 500 325

def Rect.toSVG (r: Rect) (color: Color := (1., 1., 1.)): Array (Element frame) :=
  let ls := #[line (r.x₁, r.y₁) (r.x₂, r.y₁),
              line (r.x₂, r.y₁) (r.x₂, r.y₂),
              line (r.x₂, r.y₂) (r.x₁, r.y₂),
              line (r.x₁, r.y₂) (r.x₁, r.y₁)
             ]
  ls.map λ e ↦ e.setStroke color (.px 2)

def toFrame (rs: Array (Rect × Color)): Svg frame :=
  { elements := (rs.map λ r ↦ r.1.toSVG r.2).foldr Array.append #[]}

def background: Svg frame :=
  {elements := #[
    rect (frRect.x₁, frRect.y₁) (.px (frRect.x₂ - frRect.x₁).natAbs) (.px (frRect.y₂ - frRect.y₁).natAbs)
    |>.setStroke (1., 1., 1.) (.px 2)
    |>.setFill (1., 1., 1.)
  ]}

def fr' := toFrame #[
  ⟨rect₁,  (127., 0., 0.)⟩,
  ⟨rect₂,  (0., 127., 0.)⟩,
  ⟨rect₃,  (0., 0., 127.)⟩
  ]

def fr: Svg frame := {elements := background.elements ++ fr'.elements}

#html fr.toHtml

end

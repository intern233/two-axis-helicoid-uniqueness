import TwoAxisHelicoid.PaperMainTheorems
import TwoAxisHelicoid.PaperTheorem15
import TwoAxisHelicoid.PaperSphereTheorem15
import TwoAxisHelicoid.PaperModelIntegralFormula
import TwoAxisHelicoid.PaperStandardPosition
import TwoAxisHelicoid.PaperRemark

/-!
# Complete Unconditional Formalization of the Original Annals 2009 Conjecture

Entry point assembling all completely closed, zero-extra-hypothesis theorems for
the Weber–Hoffman–Wolf uniqueness conjecture (Annals of Mathematics 169 (2009), Conjecture 1)
under both readings of `(the axis)` with the weakest positional asymptotic condition
`dist(x, H) → 0`, the HW08 symmetric nonperiodic genus-1 helicoid class, the strong `C¹`
graph-end classification (`InClassC`), and the underlying unconditional Colding–Minicozzi I/IV
thin-slab minimal-disk curvature estimate. Every declaration reduces purely to Lean's three
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

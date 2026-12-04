import TwoAxisHelicoid.PaperResolvedCrossingMultiplicity
import TwoAxisHelicoid.PaperSelfTransverseDoublePoints

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set

def spinNoTripleAt {X Y : Type*} (f : X→Y) (a b c : X) : Prop :=
  a≠b → a≠c → b≠c → f a=f b → f a≠f c

/-- Two equal charges at distinct parameters must both vanish. If the corresponding
two old points coincide, the third new point is excluded by avoidance of the old
multiple-image set. Three distinct charges are handled directly by general position. -/
theorem double_charge_no_triple {X Y : Type*} (f g : X→Y) (φ : X→ℂ)
    (atZero : ∀ t,φ t=0 → g t=f t)
    (distinct : ∀ a b,a≠b → φ a≠0 ∨ φ b≠0 → φ a≠φ b)
    (avoid : ∀ t,φ t≠0 → g t∉spinCurveMultipleImage f)
    (generic : ∀ a b c,φ a≠φ b → φ a≠φ c → φ b≠φ c → g a=g b → g a≠g c)
    (a b c : X) (good : spinNoTripleAt f a b c ∨ φ a≠0 ∨ φ b≠0 ∨ φ c≠0) : spinNoTripleAt g a b c := by
  intro ab ac bc gab gac
  have pair (x y z : X) (xy : x≠y) (same : φ x=φ y) (hit : φ x≠0 ∨ φ y≠0 ∨ φ z≠0)
      (eq : g x=g y) (eq' : g x=g z) : False := by
    have x0 : φ x=0 := by by_contra no;exact distinct x y xy (Or.inl no) same
    have y0 : φ y=0 := same ▸ x0
    have z1 : φ z≠0 := hit.resolve_left (not_ne_iff.mpr x0) |>.resolve_left (not_ne_iff.mpr y0)
    exact avoid z z1 ⟨x,y,xy,(atZero x x0).symm.trans eq',(atZero y y0).symm.trans (eq.symm.trans eq')⟩
  by_cases hit : φ a≠0 ∨ φ b≠0 ∨ φ c≠0
  · by_cases p : φ a=φ b
    · exact pair a b c ab p hit gab gac
    by_cases q : φ a=φ c
    · exact pair a c b ac q (by tauto) gac gab
    by_cases r : φ b=φ c
    · exact pair b c a bc r (by tauto) (gab.symm.trans gac) gab.symm
    exact generic a b c p q r gab gac
  · obtain ⟨ha,hb,hc⟩ : φ a=0 ∧ φ b=0 ∧ φ c=0 := by push Not at hit;exact hit
    rw [atZero a ha,atZero b hb] at gab
    rw [atZero a ha,atZero c hc] at gac
    exact (good.resolve_right hit) ab ac bc gab gac

theorem multipleImage_finite_of_circle_double_pairs {Y : Type} [TopologicalSpace Y]
    (u : C(OrientationCircle,Y)) (fin : (surfaceCurveDoublePairs u).Finite) :
    (spinCurveMultipleImage u).Finite := by
  apply (fin.image (fun q : OrientationCircle × OrientationCircle=>u q.1)).subset
  rintro z ⟨a,b,ab,ea,eb⟩
  exact ⟨(a,b),⟨ab,ea.trans eb.symm⟩,ea⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.double_charge_no_triple

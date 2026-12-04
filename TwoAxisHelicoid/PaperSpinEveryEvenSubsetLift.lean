import TwoAxisHelicoid.PaperSpinFiniteRadialInterpolation

noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Function Bundle SpinClosedScalarLoops
open scoped Topology ContDiff Manifold BigOperators

def spinBranchRadius (S A : Finset ℂ) : C(OrientationCircle,ℝ) :=
  ⟨fun a=>spinStarProfile S A (orientationRay a),(spinStarProfile_smooth S A).continuous.comp orientationRay_continuous⟩

theorem spinBranchRadius_pos (S A : Finset ℂ) (a : OrientationCircle) : 0<spinBranchRadius S A a :=
  spinStarProfile_pos _ _ _

theorem spinBranchRadius_smooth (S A : Finset ℂ) : ContDiff ℝ ∞ (fun t:ℝ=>spinBranchRadius S A (t:OrientationCircle)) :=
  (spinStarProfile_smooth S A).comp spinTurn_smooth

theorem spinBranchRadius_membership (S A : Finset ℂ) (rs : ∀ e∈S,e.im=0) (e : ℂ) (he:e∈S) :
    (‖e-I‖<spinBranchRadius S A (planeOrientationDirection (e-I)) ↔ e∈A) ∧
      spinBranchRadius S A (planeOrientationDirection (e-I))≠‖e-I‖ := by
  change (‖e-I‖<spinStarProfile S A (spinBranchRay e) ↔ _) ∧ spinStarProfile S A (spinBranchRay e)≠_
  rw [spinStarProfile_table S A rs he]
  have low := real_branch_distance_lower e (rs e he)
  by_cases member : e∈A
  · simp only [ite_eq_left member]
    exact ⟨⟨fun _=>member,fun _=>by linarith⟩,by linarith⟩
  · simp only [ite_eq_right member,add_zero]
    exact ⟨⟨fun small=>False.elim (by linarith),fun he=>False.elim (member he)⟩,by linarith⟩

theorem spinBranchRadius_total (S A T : Finset ℂ) (rs : ∀ e∈S,e.im=0) (sub : T⊆S) :
    let R:=spinBranchRadius S A
    let away := fun a (h:spinStarCurve I R a∈T) => spinStar_curve_avoids_point I _ R (spinBranchRadius_pos S A)
      (spinBranchRadius_membership S A rs _ (sub h)).2 a rfl
    (∑ e:T,wind (spinPlaneFactor (spinStarCurve I R) away e))=((T∩A).card:ℤ) := by
  classical
  intro R away
  have each (e:T) : wind (spinPlaneFactor (spinStarCurve I R) away e)=(if (e:ℂ)∈A then 1 else 0 : ℤ) := by
    rw [spinStar_curve_factor_index I R (spinBranchRadius_pos S A)
      (fun v hv => (spinBranchRadius_membership S A rs v (sub hv)).2)]
    simp only [R,(spinBranchRadius_membership S A rs e (sub e.property)).1]
  simp_rw [each]
  change (∑ e∈T.attach,if (e:ℂ)∈A then (1:ℤ) else 0)=_
  rw [Finset.sum_attach T (fun e:ℂ=>if e∈A then (1:ℤ) else 0)]
  simp

namespace SpinOddBranchModel
/-- Every even subset of real branch values has one embedded regular lift
whose spin value is given by the branch formula for every divisor spin
structure on this same curve. The lift is chosen before the divisor. -/
theorem every_even_subset_has_simultaneous_spin_curve (B : SpinOddBranchModel) (rs : ∀ e∈B.S,e.im=0)
    (A : Finset ℂ) (sub : A⊆B.S) (even : Even A.card) :
    ∃ (u : C(OrientationCircle,B.Curve)) (sm : ContMDiff 𝓘(ℝ) 𝓘(ℝ,ℂ) ∞ (fun t:ℝ=>u (t:OrientationCircle)))
      (reg : ∀ t,surfaceCurveVelocity u t≠0), Injective u ∧
      ∀ (D : Finset ℂ) (ds : D⊆B.S)
        (N : SpinDivisorNeighborhoods B.marks (B.evenDifferential ds).c)
        (K : SpinDivisorCanonicalForms (N.overlap (B.evenDifferential ds).k (B.evenDifferential ds).chart (B.evenDifferential ds).zero)),
        K.form false=B.differential D →
        surfaceCurveSpinValue _ K.square K.original_square u (sm.of_le (by simp)) reg=
          (((D∩A).card:ℤ)+1-(A.card:ℤ)/2 :ℤ)+(1:ZMod 2) := by
  let R:=spinBranchRadius B.S A
  let x:=spinStarCurve I R
  have pos:=spinBranchRadius_pos B.S A
  have smooth:=spinBranchRadius_smooth B.S A
  have away (a) : x a∉B.S := fun h=>spinStar_curve_avoids_point I _ R pos (spinBranchRadius_membership B.S A rs _ h).2 a rfl
  have total : (∑ e:B.S,wind (spinPlaneFactor x away e))=(A.card:ℤ) := by
    simpa only [Finset.inter_eq_right.mpr sub] using spinBranchRadius_total B.S A B.S rs (Subset.rfl)
  have even' : Even (∑ e : B.S,wind (B.circleBranchFactor x away e)) := by
    change Even (∑ e:B.S,wind (spinPlaneFactor x away e))
    rw [total]
    exact_mod_cast even
  obtain ⟨u,y,lift,read,sm,reg,inj⟩:=B.smooth_lift_even_base x away (spinStar_curve_smooth I R smooth)
    (spinStar_curve_regular I R pos smooth) even'
  refine ⟨u,sm,reg,inj (spinStar_curve_injective I R pos),?_⟩
  intro D ds N K form
  rw [B.winding_on_lift ds N K form x away ((spinStar_curve_smooth I R smooth).of_le (by simp))
    (spinStar_curve_regular I R pos smooth) u y lift read (sm.of_le (by simp)) reg,total,
    spinStar_curve_tangent_index I R pos smooth]
  rw [spinBranchRadius_total B.S A D rs ds]

end SpinOddBranchModel
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.SpinOddBranchModel.every_even_subset_has_simultaneous_spin_curve

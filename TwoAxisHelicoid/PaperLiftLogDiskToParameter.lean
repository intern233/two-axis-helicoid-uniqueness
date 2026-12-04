import TwoAxisHelicoid.PaperCutLeafLogarithm
import TwoAxisHelicoid.DiskMobiusDistance

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology

/-- A closed spatial log disk lifts to the global disk parameter.
The resulting function is continuous on the entire closed ball and
injective even on its boundary. -/
theorem lift_log_disk_into_conformal_parameter
    {R:ℝ}(F:C(closedBall (0:ℂ) R,E3))(Z:ℂ→E3)
    (emb:Topology.IsEmbedding (fun w:complexUnitDisk=>Z (w:ℂ)))
    (inside:∀z,F z∈range (fun w:complexUnitDisk=>Z (w:ℂ)))
    (inj:Injective F):
    ∃G:ℂ→ℂ,ContinuousOn G (closedBall 0 R) ∧ MapsTo G (closedBall 0 R) complexUnitDisk ∧
      InjOn G (closedBall 0 R) ∧ ∀z:closedBall (0:ℂ) R,Z (G z)=F z:=by
  classical
  choose g hg using inside
  have cg:Continuous g:=emb.continuous_iff.mpr ((show (fun w:complexUnitDisk=>Z (w:ℂ)) ∘ g=F from funext hg) ▸ F.continuous)
  let G(z:ℂ):ℂ:=if h:z∈closedBall (0:ℂ) R then (g ⟨z,h⟩:ℂ) else 0
  have val(z:closedBall (0:ℂ) R):G z=(g z:ℂ):=by simp only [G,dite_eq_left z.2]
  have cont:ContinuousOn G (closedBall (0:ℂ) R):=by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have eq:(closedBall (0:ℂ) R).domRestrict G=Subtype.val ∘ g:=funext val
    rw [eq];exact continuous_subtype_val.comp cg
  have eqz(z:closedBall (0:ℂ) R):Z (G z)=F z:=by rw [val];exact hg z
  refine ⟨G,cont,fun z hz=>val ⟨z,hz⟩ ▸ (g ⟨z,hz⟩).2,?_,eqz⟩
  intro u hu v hv eq
  have h:=inj ((eqz ⟨u,hu⟩).symm.trans ((congrArg Z eq).trans (eqz ⟨v,hv⟩)))
  exact congrArg Subtype.val h

/-- A small base slope controls the slope everywhere on any one
prescribed log disk, using only its exact projection and height bound. -/
theorem logarithmic_disk_global_low_threshold (R C K:ℝ)(cp:0<C) (kp:0<K):
    ∃d:ℝ,0<d ∧ ∀(F:closedBall (0:ℂ) R→E3)(P:E3→L[ℝ]ℂ)(T:E3→ℝ)(y:E3),
      T y<d*‖P y‖ → (∀v,‖P v‖≤‖v‖) → (∀z,P (F z)=Complex.exp z*P y ∧ T (F z)≤C*T y) →
        ∀z,2*K*T (F z)≤‖F z‖:=by
  let d:=Real.exp (-R)/(2*K*C)
  have den:0<2*K*C:=by positivity
  refine ⟨d,div_pos (Real.exp_pos _) den,?_⟩
  intro F P T y low np gr z
  have xlo:-R≤(z:ℂ).re:=by
    have h:=Complex.abs_re_le_norm (z:ℂ)
    have n:‖(z:ℂ)‖≤R:=by simpa only [mem_closedBall,dist_zero_right] using z.2
    exact (abs_le.mp (h.trans n)).1
  have ratio:=Real.exp_le_exp.mpr xlo
  have ray:Real.exp (-R)*‖P y‖≤‖F z‖:=by
    apply le_trans _ (np _)
    rw [(gr z).1,norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_right ratio (norm_nonneg _)
  have dl:(2*K*C)*d=Real.exp (-R):=by dsimp only [d];field_simp
  calc
    _≤(2*K*C)*T y:=by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (gr z).2 (show 0≤2*K by positivity)
    _≤(2*K*C)*(d*‖P y‖):=mul_le_mul_of_nonneg_left low.le den.le
    _≤‖F z‖:=by rw [←mul_assoc,dl];exact ray

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.lift_log_disk_into_conformal_parameter
#print axioms TwoAxisHelicoid.Paper.logarithmic_disk_global_low_threshold

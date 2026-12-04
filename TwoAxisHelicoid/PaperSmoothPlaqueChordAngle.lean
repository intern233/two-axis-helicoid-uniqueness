import TwoAxisHelicoid.PaperSingleSheetLeafIsOpenInSupport
import Mathlib.Analysis.Calculus.ContDiff.RCLike

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Metric Filter Function Topology
open scoped Topology ContDiff RealInnerProductSpace

theorem injective_plane_map_lower_norm (D:ℂ→L[ℝ]E3) (inj:Injective D):
    ∃c:ℝ,0<c ∧ ∀v:ℂ,c*‖v‖≤‖D v‖:=by
  obtain ⟨Q,left⟩:=D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let T:=Q.toContinuousLinearMap
  have eq (v:ℂ):T (D v)=v:=congrArg (fun m:ℂ→ₗ[ℝ]ℂ=>m v) left
  let m:=‖T‖+1
  have mp:0 < m:=by dsimp [m];positivity
  refine ⟨m⁻¹,inv_pos.mpr mp,?_⟩
  intro v
  rw [inv_mul_eq_div,div_le_iff₀ mp]
  calc ‖v‖=‖T (D v)‖:=congrArg norm (eq v).symm
       _ ≤ ‖T‖*‖D v‖:=T.le_opNorm _
       _ ≤ ‖D v‖*m:=by dsimp [m];nlinarith [norm_nonneg (D v)]

theorem immersed_patch_tangential_chords {F:ℂ→E3} (sm:ContDiffAt ℝ ∞ F 0) (inj:Injective (fderiv ℝ F 0))
    (n:E3) (unit:‖n‖=1) (orth:∀v:ℂ,inner ℝ (fderiv ℝ F 0 v) n=0):
    ∃U∈𝓝 (0:ℂ),∀u∈U,∀v∈U,|inner ℝ (F v-F u) n|≤‖F v-F u‖/4:=by
  let D:=fderiv ℝ F 0
  obtain ⟨c,cp,low⟩:=injective_plane_map_lower_norm D inj
  let E:ℂ→E3:=F-⇑D
  have strict:HasStrictFDerivAt E (0:ℂ→L[ℝ]E3) 0:=by
    have df:HasStrictFDerivAt F D 0:=sm.hasStrictFDerivAt (by simp)
    have e:=df.sub D.hasStrictFDerivAt
    rw [sub_self] at e;exact e
  let k:NNReal:=⟨c/8,(by positivity)⟩
  obtain ⟨U,ou,lip⟩:=strict.exists_lipschitzOnWith_of_nnnorm_lt k (by rw [nnnorm_zero];change 0<c/8;positivity)
  refine ⟨U,ou,?_⟩
  intro u hu v hv
  have err:‖E v-E u‖≤c/8*‖v-u‖:=by
    have le:=lip.dist_le_mul v hv u hu
    rw [dist_eq_norm,dist_eq_norm] at le;exact le
  have decomposition:F v-F u=(E v-E u)+D (v-u):=by change F v-F u=(F v-D v-(F u-D u))+D (v-u);rw [map_sub];abel
  have rev:D (v-u)=(F v-F u)-(E v-E u):=by rw [decomposition];abel
  have size:=norm_sub_le (F v-F u) (E v-E u)
  have co:=low (v-u)
  rw [←rev] at size
  have tang:|inner ℝ (F v-F u) n|≤‖E v-E u‖:=by
    rw [decomposition,inner_add_left,orth,add_zero]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [unit,mul_one])
  nlinarith only [err,co,size,tang,norm_nonneg (E v-E u)]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.immersed_patch_tangential_chords

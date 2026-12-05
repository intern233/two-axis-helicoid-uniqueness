import TwoAxisHelicoid.PaperOneUniformRelativeErrorInThePunctureControlsAllTrueMeromorphicHeightSamplesNearTheEnd
import TwoAxisHelicoid.PaperActualPathsOfStrictlyHighHeightStartingOnOneProperHolomorphicHalfplaneBranchRemainOnThatVeryBranch

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex
open scoped Topology unitInterval

/-- A genuine pole and a transverse chart with uniformly small relative
oscillation exclude any actual material transport that keeps the relative
puncture coordinate small while making a fixed macroscopic planar step. -/
theorem an_extra_proper_upper_height_branch_is_impossible_under_actual_relative_puncture_transport
    {M:Type*}[TopologicalSpace M][T2Space M](E:PuncturedComplexEnd M)(h:M→ℝ)(F:ℂ→ℂ)
    (mer:MeromorphicAt F 0){n:ℕ}(ord:meromorphicOrderAt F 0=((-(n:ℤ):ℤ):WithTop ℤ))
    (height:∀ᶠ z in 𝓝[≠] (0:ℂ),(F z).re=h (E.coord.symm z))
    (P:M→ℂ)(J:ℂ→M){B D:ℝ}(bp:0<B)(bd:B<D)
    (loc:IsLocalHomeomorphOn J {w:ℂ|B<w.re})(proper:IsProperMap (fun w:{w:ℂ|D≤w.re}=>J w.val))
    (law:∀w:ℂ,B<w.re→J w∈E.coord.source ∧ h (J w)=w.re ∧ F (E.coord (J w))=w)
    (modulus:∀ε>0,∃δ>0,∀z w:ℂ,D<z.re→‖w-z‖≤δ*(z.re-D)→‖P (J w)-P (J z)‖<ε*‖P (J z)‖)
    (transport:∀θ>0,∀r>0,∀T:ℝ,∃t>T,∃γ:C(unitInterval,M),γ 0=J (t:ℂ) ∧ ‖E.coord (J (t:ℂ))‖<r ∧
      (∀u,γ u∈E.coord.source ∧ ‖E.coord (γ u)-E.coord (J (t:ℂ))‖<θ*‖E.coord (J (t:ℂ))‖) ∧
      (1/2)*‖P (J (t:ℂ))‖≤‖P (γ 1)-P (J (t:ℂ))‖):False:=by
  obtain ⟨δ,dp,continuity⟩:=modulus (1/4) (by norm_num)
  let η:=min (δ/4) (1/4:ℝ)
  have ep:0<η:=lt_min (div_pos dp (by norm_num)) (by norm_num)
  obtain ⟨θ,θp,r,rp,pole⟩:=each_true_meromorphic_pole_has_a_uniform_relative_modulus_on_the_punctured_disk mer ord η ep
  obtain ⟨a,ap,valid⟩:=Metric.mem_nhds_iff.mp (show {z:ℂ|z≠0 → (F z).re=h (E.coord.symm z)}∈𝓝 0 from eventually_nhdsWithin_iff.mp height)
  obtain ⟨t,ht,γ,root,zsmall,path,step⟩:=transport (min θ 1) (lt_min θp zero_lt_one) (min r (a/3)) (lt_min rp (by positivity)) (2*D+1)
  have hd:0<D:=bp.trans bd
  have tp:0<t:=by linarith
  have dt:D<t:=by linarith
  have bt:B<t:=bd.trans dt
  let z:=E.coord (J (t:ℂ))
  have zn:z≠0:=E.coord_ne_zero ((law _ bt).1)
  have fz:F z=(t:ℂ):=(law _ bt).2.2
  let H:=fun p:M=>F (E.coord p)
  have err(u:unitInterval):‖H (γ u)-(t:ℂ)‖<η*t:=by
    have rr:‖z‖<r:=zsmall.trans_le (min_le_left _ _)
    have close:‖E.coord (γ u)-z‖<θ*‖z‖:=(path u).2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _))
    have e:=pole z (E.coord (γ u)) zn rr close
    rw [fz,Complex.norm_real,Real.norm_of_nonneg tp.le] at e
    exact e
  have realh(u:unitInterval):(H (γ u)).re=h (γ u):=by
    have close:‖E.coord (γ u)-z‖<1*‖z‖:=(path u).2.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))
    have tri:=norm_sub_le_norm_sub_add_norm_sub (E.coord (γ u)) z (0:ℂ)
    simp only [sub_zero] at tri
    have za:‖z‖<a/3:=zsmall.trans_le (min_le_right _ _)
    have ball: E.coord (γ u)∈Metric.ball (0:ℂ) a:=mem_ball_zero_iff.mpr (by linarith)
    have hi:=valid ball (E.coord_ne_zero (path u).1)
    rwa [E.coord.left_inv (path u).1] at hi
  have stay(u:unitInterval):D<h (γ u):=by
    have dif:=Complex.abs_re_le_norm (H (γ u)-(t:ℂ))
    rw [Complex.sub_re,Complex.ofReal_re,realh] at dif
    have lower:=neg_le_of_abs_le (dif.trans (err u).le)
    have ηt:=mul_le_mul_of_nonneg_right (min_le_right (δ/4) (1/4:ℝ)) tp.le
    change η*t≤(1/4:ℝ)*t at ηt
    linarith only [lower,ηt,ht,hd]
  have same:=an_actual_material_path_above_a_higher_cutoff_stays_on_its_original_proper_halfplane_inverse h H J bd loc proper
    (fun w hw=>⟨(law w hw).2.1,(law w hw).2.2⟩) γ stay (start:=(t:ℂ)) dt root.symm 1
  have small:‖H (γ 1)-(t:ℂ)‖≤δ*(t-D):=by
    have e:η*t≤(δ/4)*t:=mul_le_mul_of_nonneg_right (min_le_left _ _) tp.le
    have ge:t/4≤t-D:=by linarith only [ht,hd]
    have a:=mul_le_mul_of_nonneg_left ge dp.le
    linarith only [e,(err 1).le,a,show δ*(t/4)=δ/4*t by ring]
  have crow:=continuity (t:ℂ) (H (γ 1)) dt small
  rw [same] at crow
  linarith only [step,crow,norm_nonneg (P (J (t:ℂ)))]
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.an_extra_proper_upper_height_branch_is_impossible_under_actual_relative_puncture_transport

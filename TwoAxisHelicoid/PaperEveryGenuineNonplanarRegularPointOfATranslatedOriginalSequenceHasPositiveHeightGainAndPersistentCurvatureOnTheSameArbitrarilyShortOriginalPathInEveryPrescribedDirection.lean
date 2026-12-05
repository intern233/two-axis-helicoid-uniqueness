import TwoAxisHelicoid.PaperInEveryShortOriginalMaterialPathWindowAroundTheCenterOfAGenuineTranslatedLimitDiskEitherTheGermIsPlanarOrCurvaturePersistsOnTheSameAccessibleSheet
import TwoAxisHelicoid.PaperEveryMaterialSequenceWhoseTranslatedSecondaryPositionsConvergeToARegularPointHasATrueCenteredLimitDiskThroughTheSameMarkedSequence

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology InnerProductSpace
open scoped RealInnerProductSpace Topology ContDiff

theorem every_mark_converging_to_a_regular_nonplanar_germ_has_a_true_curved_successor_with_positive_gain_in_any_converging_direction_within_arbitrarily_small_physical_length
    (s:PaperSurface)(q p:ℕ→s.carrier)(l:Ultrafilter ℕ)(a t:ℕ→ℝ)(ap:∀i,0<a i)(tp:∀i,0<t i)
    {N:E3→E3}(normal:IsGeometricUnitNormalField s.image N)
    (m:ℕ→E3){u:E3}(mu:‖u‖=1)(um:∀i,‖m i‖=1)(ml:Tendsto m (l:Filter ℕ) (𝓝 u)){R:ℝ}(rp:0<R):
    let o:=fun i=>a i • coordinateToEuclidean (s.position (q i))
    let b:=fun i=>a i/t i
    let Z:=fun i=>coordinateToEuclidean ∘ centeredCurvatureDilation s.position (q i) (b i)
    let S:=ActualSecondaryCurvatureConcentrations s a t o (l:Filter ℕ)
    ∀{y:E3},y∉S→Tendsto (fun i=>Z i (p i)) (l:Filter ℕ) (𝓝 y) →
    (∀n:E3,‖n‖=1→¬HasCenteredOriginalFlatGerm s q b l n (inner ℝ n y) y) →
    ∃c>0,∀ᶠ i in (l:Filter ℕ),∃v:s.carrier,HasShortPhysicalPath (Z i) (p i) v R ∧
      c ≤ inner ℝ (m i) (Z i v-Z i (p i)) ∧ c ≤ surfaceCurvatureScale (fun w=>b i • s.position w) v := by
  classical
  intro o b Z S y free hit nonflat
  have bp(i:ℕ):0<b i:=div_pos (ap i) (tp i)
  have closed:IsClosed S:=the_actual_secondary_curvature_concentration_set_is_closed _ _ _ _ _
  obtain ⟨Q,atY,marked⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s q p l a t ap tp free hit
  obtain ⟨d,dp,dr,travel⟩:=Q.every_short_path_budget_contains_one_fixed_parameter_subdisk_on_the_actual_marked_sheet bp (half_pos rp)
  let F:=coordinateToEuclidean ∘ Q.position
  let h:=fun z=>inner ℝ u (F z)
  have start:(0:ℂ)∈ball 0 Q.radius:=mem_ball_self Q.positive
  have cf:ContinuousAt F 0:=coordinateToEuclidean.continuous.continuousAt.comp (Q.analytic 0 start).continuousAt
  have near:∀ᶠ z in 𝓝 (0:ℂ),F z∉S:=cf.tendsto.eventually (closed.isOpen_compl.mem_nhds (show F 0∉S from fun mem=>free (atY ▸ mem)))
  have sample:∃z∈ball (0:ℂ) d,F z∉S ∧ h 0<h z:=by
    by_contra! no
    apply nonflat u mu
    rw [←atY]
    apply Q.a_local_height_extremum_gives_an_actual_planar_germ u start (Or.inr ?_)
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self dp),near] with z hz reg
    exact no z hz reg
  obtain ⟨z,hz,zfree,gain⟩:=sample
  have inside:=ball_subset_ball dr.le hz
  let v:=fun i=>Q.parameter i z
  have lim:Tendsto (fun i=>Z i (v i)) (l:Filter ℕ) (𝓝 (F z)):=coordinateToEuclidean.continuous.continuousAt.tendsto.comp (Q.values.tendsto_at inside)
  obtain ⟨P,atZ,vmark⟩:=at_any_point_outside_the_true_secondary_curvature_set_every_convergent_marked_sequence_yields_a_centered_original_analytic_limit_disk_with_the_same_centers s q v l a t ap tp zfree lim
  let g:=h z-h 0
  have gp:0<g:=sub_pos.mpr gain
  let e:=min (R/2) (g/4)
  have ep:0<e:=lt_min (half_pos rp) (by dsimp only [g];linarith only [gain])
  have nf:¬∃n:E3,‖n‖=1 ∧ HasCenteredOriginalFlatGerm s q b l n (inner ℝ n (coordinateToEuclidean (P.position 0))) (coordinateToEuclidean (P.position 0)):=by
    rintro ⟨n,nu,seed⟩
    rw [atZ] at seed
    have constant:=Q.a_genuine_planar_germ_at_one_of_its_values_fills_the_whole_disk bp n _ inside seed
    apply nonflat n nu
    refine ⟨Q,0,start,atY,?_⟩
    filter_upwards [isOpen_ball.mem_nhds start] with v hv
    exact (constant v hv).trans ((constant 0 start).symm.trans (congrArg (inner ℝ n) atY))
  obtain ⟨c,cp,curved⟩:=(P.curvature_persists_in_every_short_material_window_unless_the_germ_at_its_center_is_planar bp normal ep).resolve_left nf
  have climb:Tendsto (fun i=>inner ℝ (m i) (Z i (v i)-Z i (p i))) (l:Filter ℕ) (𝓝 g):=by
    have eq:inner ℝ u (F z-y)=g:=by rw [inner_sub_right,←atY];rfl
    exact eq ▸ ml.inner (lim.sub hit)
  refine ⟨min c (g/4),lt_min cp (by linarith only [gp]),?_⟩
  filter_upwards [marked,vmark,travel,curved,climb.eventually_const_lt (half_lt_self gp)] with i pm vm route ⟨w,short,curv⟩ up
  rw [vm] at short
  have first:=route z hz
  rw [pm] at first
  have total:HasShortPhysicalPath (Z i) (p i) w R:=by
    simpa only [mul_div_cancel₀ R (two_ne_zero' ℝ)] using first.trans_double (short.mono (min_le_left _ _))
  have norm:‖Z i w-Z i (v i)‖≤e:=by simpa only [←dist_eq_norm] using short.dist_le
  have slope:|inner ℝ (m i) (Z i w-Z i (v i))|≤e:=(abs_real_inner_le_norm _ _).trans (by rw [um i,one_mul];exact norm)
  refine ⟨w,total,(min_le_right _ _).trans ?_,(min_le_left _ _).trans curv⟩
  rw [show Z i w-Z i (p i)=(Z i w-Z i (v i))+(Z i (v i)-Z i (p i)) by abel,inner_add_right]
  linarith only [neg_le_of_abs_le slope,show e≤g/4 from min_le_right _ _,up]

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_mark_converging_to_a_regular_nonplanar_germ_has_a_true_curved_successor_with_positive_gain_in_any_converging_direction_within_arbitrarily_small_physical_length

import TwoAxisHelicoid.PaperAConnectedExteriorWithOneUnorientedNormalLineOnEachOverlappingRadialBandHasCoherentSignedNormals
import TwoAxisHelicoid.PaperEverySphericalShellOfEveryOriginalBlowdownContainsARegularPointWithBothSignedMaterialNormalLimits
import TwoAxisHelicoid.PaperOneEndBallExterior
import TwoAxisHelicoid.UnmarkedPositionalGraph
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric InnerProductSpace
open scoped Topology RealInnerProductSpace ContDiff Manifold

/-- At arbitrarily large physical scales the original normal on a single annulus
escapes both caps about every chosen axis. The axis can be chosen anew on
each annulus. The logarithmic radius uses the global continuous function
log(1 + ‖X‖). -/
theorem arbitrarily_large_original_annuli_escape_every_unoriented_normal_axis
    (s:PaperSurface){N:E3→E3}(normal:IsGeometricUnitNormalField s.image N):
    let X:=coordinateToEuclidean ∘ s.position
    ∀K:ℕ,∃j:ℕ,K≤j ∧ ∀v:E3,‖v‖=1 → ∃p:s.carrier,
      |Real.log (1+‖X p‖)-j|<1 ∧ 1/8≤dist (N (X p)) v ∧ 1/8≤dist (N (X p)) (-v):=by
  classical
  intro X K
  by_contra! fail
  let _:=punctured_torus_is_path_connected s.modelTorus
  let _ : PathConnectedSpace s.carrier:=s.topologicalType.symm.pathConnectedSpace
  let _ : LocallyCompactSpace s.carrier:=ChartedSpace.locallyCompactSpace ℂ _
  let _ : LocallyConnectedSpace s.carrier:=ChartedSpace.locallyConnectedSpace ℂ _
  let _ : SecondCountableTopology s.carrier:=s.closedEmbedding.isEmbedding.secondCountableTopology
  have prop:IsProperMap X:=(surfaceCartesianEquiv.symm.toHomeomorph.isClosedEmbedding.comp s.closedEmbedding).isProperMap
  have one:HasExactlyOneEnd s.carrier:=(exactly_one_end_iff_connected_compact_tails (CompactExhaustion.choice s.carrier)).mpr (punctured_handle_connected_tails s.topologicalType)
  let U(q:s.carrier):=Real.log (1+‖X q‖)
  have up(q:s.carrier):0<1+‖X q‖:=by positivity
  have cu:Continuous U:=(continuous_const.add prop.continuous.norm).log fun q=>(up q).ne'
  have large(t:ℝ):IsConnected {q:s.carrier|t<U q}:=by
    have eq:{q:s.carrier|t<U q}={q:s.carrier|Real.exp t-1<dist (X q) 0}:=by
      ext q
      change t<Real.log (1+‖X q‖) ↔ Real.exp t-1<dist (X q) 0
      rw [←Real.exp_lt_exp,Real.exp_log (up q),dist_zero_right];constructor <;> intro h <;> linarith
    rw [eq]
    exact paper_lemma_4_3 s.smooth s.immersion s.minimal prop one 0 _
  obtain ⟨p₀,_⟩:=(large 0).nonempty
  obtain ⟨d,hd⟩:=exists_nat_gt (U p₀)
  let b:=K+d
  have base:U p₀<(b:ℝ):=hd.trans_le (by exact_mod_cast Nat.le_add_left d K)
  let T (q:s.carrier):=U q-b
  have bin(k:ℕ):K≤b+k:=by dsimp [b];omega
  choose v unit skip using fun k:ℕ=>fail (b+k) (bin k)
  have ex:IsConnected {p:s.carrier|0<T p}:=by simpa only [T,sub_pos] using large (b:ℝ)
  have center(k:ℕ):∃p:s.carrier,T p=(k:ℝ)+1/2:=by
    obtain ⟨q,hq⟩:=(large ((b:ℝ)+k+1/2)).nonempty
    change (b:ℝ)+k+1/2<U q at hq
    obtain ⟨p,eq⟩:=intermediate_value_univ p₀ q cu (show (b:ℝ)+k+1/2∈Icc (U p₀) (U q) from ⟨by linarith [(show (0:ℝ)≤k by positivity)],hq.le⟩)
    exact ⟨p,by dsimp [T];linarith⟩
  obtain ⟨m,_,caps⟩:=connected_exterior_with_moving_flat_normal_lines_has_one_signed_orientation_on_every_band
    T (N ∘ X) (cu.sub continuous_const) (original_geometric_normal_in_physical_chart s rfl normal).1 ex center v unit (by
      intro k p hp
      have h:|Real.log (1+‖X p‖)-((b+k:ℕ):ℝ)|<1:=by simpa only [Nat.cast_add,sub_add_eq_sub_sub,T,U] using hp
      by_cases left:dist (N (X p)) (v k)<1/8
      · exact Or.inl left
      · exact Or.inr (skip k p h (le_of_not_gt left)))
  let a(k:ℕ):=Real.exp (-((b:ℝ)+k))
  have ap(k):0<a k:=Real.exp_pos _
  have sh:Tendsto a atTop (𝓝 0):=Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop))
  obtain ⟨f,S,L,l,inc,_,_,_,_,finer,blow,reg,hits,outside,⟨A⟩,_⟩:=paper_raw_blowdown_regular_atlas s a ap sh
  let F:=(l:Filter ℕ)
  have shrink: Tendsto (a ∘ f) atTop (𝓝 0):=sh.comp inc.tendsto_atTop
  have good:∀ᶠ r:ℝ in 𝓝 1,0<r ∧ |Real.log r|<1:=
    (lt_mem_nhds one_pos).and (((Real.continuousAt_log one_ne_zero).abs.tendsto).eventually_lt_const (by norm_num:|Real.log 1|<(1:ℝ)))
  obtain ⟨δ,dp,inRange⟩:=Metric.mem_nhds_iff.mp good
  obtain ⟨x,rad,double⟩:=every_open_spherical_shell_contains_a_regular_double_point_of_the_same_original_blowdown s normal finer shrink A blow reg hits outside 1 δ one_pos dp
  have hx:0<‖x‖ ∧ |Real.log ‖x‖|<1:=inRange (by simpa only [mem_ball,Real.dist_eq] using rad)
  obtain ⟨p,q,cp,cq,np,nq⟩:=both_signed_chart_normals_are_material_limits_at_each_actual_regular_double_point s normal finer A reg hits outside double
  have near(z:ℕ→s.carrier)(cz:Tendsto (fun i=>a (f i) • X (z i)) F (𝓝 x)):
      ∀ᶠ i in F,0<T (z i) ∧ |T (z i)-(f i:ℝ)|<1:=by
    have lim:=((shrink.mono_left finer).add cz.norm).log (by simpa using hx.1.ne')
    have localized:=lim.abs.eventually_lt_const (show |Real.log (0+‖x‖)|<1 by simpa using hx.2)
    have mature:∀ᶠ i in F,2≤f i:=((inc.tendsto_atTop.eventually_ge_atTop 2).filter_mono finer)
    filter_upwards [localized,mature] with i hi fi
    have eq:Real.log ((a ∘ f) i+‖a (f i) • X (z i)‖)=T (z i)-(f i:ℝ):=by
      rw [norm_smul,Real.norm_of_nonneg (ap _).le,comp_apply,←mul_one_add,Real.log_mul (ap _).ne' (up _).ne']
      dsimp only [T,U,a];rw [Real.log_exp];ring
    change |Real.log ((a ∘ f) i+‖a (f i) • X (z i)‖)|<1 at hi
    rw [eq] at hi
    exact ⟨by linarith [(show (2:ℝ)≤f i by exact_mod_cast fi),(abs_lt.mp hi).1],hi⟩
  have capPair:∀ᶠ i in F,dist (N (X (p i))) (N (X (q i)))≤1/4:=by
    filter_upwards [near p cp,near q cq] with i pi qi
    have hp:=caps (f i) (p i) pi.1 pi.2
    have hq:=caps (f i) (q i) qi.1 qi.2
    change dist (N (X (p i))) (m (f i))<1/8 at hp
    change dist (N (X (q i))) (m (f i))<1/8 at hq
    linarith [dist_triangle (N (X (p i))) (m (f i)) (N (X (q i))),dist_comm (N (X (q i))) (m (f i))]
  let u:=euclideanUnitChartNormal (A.patches x double.1).position 0
  have result:dist u (-u)≤1/4:=le_of_tendsto (np.dist nq) capPair
  have normU:‖u‖=1:=euclideanUnitChartNormal_unit ((A.patches x double.1).regular 0 (mem_ball_self (by norm_num)))
  rw [dist_eq_norm,sub_neg_eq_add,←two_smul ℝ,norm_smul,normU] at result
  norm_num at result

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.arbitrarily_large_original_annuli_escape_every_unoriented_normal_axis

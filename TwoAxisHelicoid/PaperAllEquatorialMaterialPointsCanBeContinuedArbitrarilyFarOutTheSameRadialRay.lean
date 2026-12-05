import TwoAxisHelicoid.PaperMonotoneRadialTravelBudgetsGlueAcrossArbitrarilyManyGenuineProjectionDisks
import TwoAxisHelicoid.PaperAllOriginalComparableCylindersHaveFixedRelativeProjectionDisksOfVanishingSlope
import TwoAxisHelicoid.PaperLargeComparableEquatorialCylindersContainOnlyTransversePointsOfTheMaterialProjection
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology RealInnerProductSpace unitInterval
/-- Every sufficiently distant original material point in the low equatorial
cone extends outward along its exact projected ray for any specified distance.
The sharp accumulated cost is at most epsilon times the *change in radius*,
so the same cone and projection transversality survive the whole path. -/
theorem every_low_equatorial_material_point_lifts_every_outward_radius_with_linear_increment_bound
    (s:PaperSurface)(N:s.carrier→E3)(nc:Continuous N)(unit:∀q,‖N q‖=1)
    (orth:∀q v,inner ℝ (coordinateToEuclidean (fderiv ℝ (s.position ∘ (chartAt ℂ q).symm) ((chartAt ℂ q) q) v)) (N q)=0)
    {m:E3}(mu:‖m‖=1)
    (tilt:∀κ>0,∀ε>0,∃R>0,∀p:s.carrier,let y:=coordinateToEuclidean (s.position p)
      R≤‖y‖→κ≤‖‖y‖⁻¹ • y-inner ℝ (‖y‖⁻¹ • y) m • m‖→‖N p-m‖<ε ∨ ‖N p+m‖<ε):
    let X:=coordinateToEuclidean ∘ s.position
    ∀ε>0,∃B>0,∀r≥B,∀T≥r,∀u:E3,‖u‖=1→inner ℝ u m=0→∀p:s.carrier,
      fixedNormalProjection m (X p)=r • u→|inner ℝ m (X p)|≤r/2→
      let a:=fun t:unitInterval=>r+(t:ℝ)*(T-r)
      ∃g:C(unitInterval,s.carrier),g 0=p ∧ ∀t:unitInterval,
        fixedNormalProjection m (X (g t))=a t • u ∧ |inner ℝ m (X (g t)-X p)|≤ε*(a t-r) ∧
          |inner ℝ m (X (g t))|≤a t/2 ∧ inner ℝ m (N (g t))≠0:=by
  intro X ε ep
  let k:=min ε (1/2:ℝ)
  have kp:0<k:=lt_min ep (by norm_num)
  obtain ⟨A,ap,disks⟩:=all_large_equatorial_cylinders_have_uniform_original_projection_disks_of_arbitrarily_small_slope s N nc unit orth mu tilt k kp
  obtain ⟨D,_,transv⟩:=distant_comparable_equatorial_cylinders_only_contain_projection_regular_points X N mu tilt
  refine ⟨max A D,ap.trans_le (le_max_left _ _),?_⟩
  intro r rb T rT u un um p start ht a
  have ar:A≤r:=(le_max_left _ _).trans rb
  have dr:D≤r:=(le_max_right _ _).trans rb
  have rp:0<r:=ap.trans_le ar
  have a0:a 0=r:=by dsimp [a];ring
  have rising:Monotone a:=fun i j le=>add_le_add_right (mul_le_mul_of_nonneg_right (show (i:ℝ)≤(j:ℝ) from le) (sub_nonneg.mpr rT)) r
  have rle(t:unitInterval):r≤a t:=a0 ▸ rising (show (0:unitInterval)≤t from bot_le)
  let β:C(unitInterval,E3):=⟨fun t=>a t • u,by dsimp [a];fun_prop⟩
  let Q:=fun q:s.carrier=>fixedNormalProjection m (X q)
  let h:=fun q:s.carrier=>inner ℝ m (X q)
  have scale(t:unitInterval){q:s.carrier}(eq:Q q=β t):‖Q q‖=a t:=by
    rw [eq];change ‖a t • u‖=a t;rw [norm_smul,Real.norm_of_nonneg (rp.trans_le (rle t)).le,un,mul_one]
  have height(t:unitInterval){q:s.carrier}(est:|h q-h p|≤k*(a t-a 0)):|h q|≤a t/2:=by
    have b:=abs_add_le (h q-h p) (h p)
    rw [sub_add_cancel] at b
    rw [a0] at est
    have c:=mul_le_mul_of_nonneg_right (min_le_right ε (1/2:ℝ)) (sub_nonneg.mpr (rle t))
    change |h p|≤r/2 at ht
    linarith only [b,ht,c,est,show k=min ε (1/2) from rfl]
  have qs:Q p=β 0:=by change fixedNormalProjection m (X p)=a 0 • u;rw [a0];exact start
  apply (a_monotone_travel_budget_lifts_a_compact_path_with_its_exact_accumulated_cost β a Q h p (ρ:=r/32) (k:=k) (by positivity) qs ?_).imp
  · rintro g ⟨root,good⟩
    refine ⟨root,?_⟩
    intro t
    obtain ⟨qproj,err⟩:=good t
    have qh:=height t err
    have qn:=scale t qproj
    have atp:=rp.trans_le (rle t)
    refine ⟨qproj,?_,qh,transv (a t) (dr.trans (rle t)) (g t) (by change a t/2≤‖Q _‖;rw [qn];linarith)
      (by change ‖Q _‖≤2*a t;rw [qn];linarith) (by change |h _|≤a t;linarith only [qh,atp])⟩
    rw [inner_sub_right]
    rw [a0] at err
    exact err.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr (rle t)))
  · intro t q eq est
    have qh:=height t est
    have qn:=scale t eq
    have atp:=rp.trans_le (rle t)
    have phys:fixedNormalProjection m (X q)=a t • u:=eq
    obtain ⟨F,F0,cf,data⟩:=disks (a t) (ar.trans (rle t)) q
      (by change a t/2≤‖Q _‖;rw [qn];linarith) (by change ‖Q _‖≤2*a t;rw [qn];linarith)
      (by change |inner ℝ (X q) m|≤a t;rw [real_inner_comm];change |h q|≤a t;linarith only [qh,atp])
    let v:=fun z:unitInterval=>β z-β t
    have vc:Continuous v:=β.continuous.sub continuous_const
    have small(z:unitInterval)(hz:dist (β z) (β t)<r/32):v z∈ball (0:E3) (a t/32):=by
      rw [mem_ball_zero_iff];change ‖β z-β t‖<_;rw [←dist_eq_norm];linarith only [hz,rle t]
    refine ⟨F ∘ v,cf.comp vc.continuousOn (fun z hz=>small z hz),?_,?_⟩
    · simpa only [Function.comp_apply,v,sub_self] using F0
    intro z tz hz
    have veq:v z=(a z-a t) • u:=by change a z • u-a t • u=_;rw [sub_smul]
    have perp:inner ℝ (v z) m=0:=by rw [veq,real_inner_smul_left,um,mul_zero]
    obtain ⟨eqp,err⟩:=data _ (small z hz) perp
    rw [map_sub,phys] at eqp
    refine ⟨?_,?_⟩
    · change fixedNormalProjection m (X (F (v z)))=a z • u
      rw [sub_eq_iff_eq_add.mp eqp,veq,sub_smul,sub_add_cancel]
    · change |inner ℝ m (X (F (v z)))-inner ℝ m (X q)|≤_
      rw [←inner_sub_right]
      have normV:‖v z‖=a z-a t:=by rw [veq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (rising tz)),un,mul_one]
      rwa [normV] at err
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.every_low_equatorial_material_point_lifts_every_outward_radius_with_linear_increment_bound

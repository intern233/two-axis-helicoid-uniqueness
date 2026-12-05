import TwoAxisHelicoid.PaperOppositeTrueRadialMaterialSheetsDevelopQuantitativelySeparatedTransverseConjugateFlux
import TwoAxisHelicoid.PaperEveryTrueOppositeMacroscopicSheetPairHasCommonPhysicalRadialSectionsWithUniformPrimaryNormalBound
import TwoAxisHelicoid.PaperTheTrueInterleavedOriginalMacroscopicSheetsHaveSharpSmallVerticalSeparationOnEachCompleteTurn
import TwoAxisHelicoid.PaperOrientedTangentComplex
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Topology Metric Complex Matrix InnerProductSpace
open scoped Matrix Topology RealInnerProductSpace ContDiff Manifold
/-- Any genuine pair supplies a pair of points over the same radius and
angle whose true conjugates separate by a definite fraction of the
radial interval. The concomitant spatial separation is only the graph
slope times the circumference. -/
theorem genuine_interleaved_original_sheets_produce_spatially_close_points_with_uniformly_separated_true_end_conjugates
    (s:PaperSurface){K:Set s.carrier}{Q:s.carrier→Fin 3→ℝ}{ν:E3→E3}
    (normal:IsGeometricUnitNormalField s.image ν)
    (law:∀ (p:ℂ→s.carrier) (u:ℂ),p u∉K→DifferentiableAt ℝ (s.position ∘ p) u→
      DifferentiableAt ℝ (Q ∘ p) u ∧ ∀v:ℂ,
        fderiv ℝ (Q ∘ p) u v= -(surfaceCartesianEquiv (ν (coordinateToEuclidean (s.position (p u)))) ⨯₃ fderiv ℝ (s.position ∘ p) u v))
    {a:ℝ}(ap:0<a){q:s.carrier}{ℓ L σ lo hi:ℝ}{n:ℕ}
    (lp:0<ℓ)(scale:ℓ≤lo)(span:lo<hi)(outer:hi<(7/12:ℝ)*L)
    (turns:24≤n)(sp:0≤σ)(small:σ≤1/2)
    (P:OppositelyOrientedOriginalInterleavingSheets s ν a q ℓ L n σ)(φ:ℝ)
    (angle:φ∈Ioo (P.first.α+Real.pi/2) (P.first.α+2*Real.pi*((n-1:ℕ):ℝ)-Real.pi/2)) :
    let X:=fun w:s.carrier=>a • coordinateToEuclidean (s.position w)
    let Y:=fun w:s.carrier=>a • coordinateToEuclidean (Q w)
    let W:=hi+3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+hi)
    (∀w:s.carrier,dist (X w) (X q)≤W → w∉K) →
      ∃u v:s.carrier,dist (X u) (X q)≤W ∧ dist (X v) (X q)≤W ∧
        dist (X u) (X v)≤2*Real.pi*(σ*hi) ∧ (hi-lo)/4≤dist (Y u) (Y v):=by
  intro X Y W outside
  let A:=coordinateToEuclidean ∘ P.first.T.symm
  let m:=A ![0,0,1]
  let d:=A ![Real.cos φ,Real.sin φ,0]
  let w:=fun r:ℝ=>(Real.log r:ℂ)+(φ:ℂ)*I
  let p:=P.first.Ψ ∘ w
  let h:=P.first.u ∘ w
  let j:=fun r:ℝ=>P.secondHeight (r,φ)
  let D:=Ioo ((3/4:ℝ)*ℓ) ((7/12:ℝ)*L)
  let B:=coordinateToEuclidean (surfaceCartesianEquiv m ⨯₃ surfaceCartesianEquiv d)
  let δ:=fun r:ℝ=>inner ℝ B (Y (p r))
  have fits:=scale.trans_lt (span.trans outer)
  have lpL:0<L:=by linarith only [fits,lp]
  have allIn:Icc lo hi⊆D:=fun r hr=>⟨by linarith only [lp,scale,hr.1],hr.2.trans_lt outer⟩
  obtain ⟨mu,du,orth,v,data⟩:=all_macroscopic_opposite_original_sheets_have_true_continuous_radial_sections_with_a_uniform_primary_normal_angle s normal ap lp fits turns sp small P φ angle
  let Δ:=fun r:ℝ=>δ r-inner ℝ B (Y (v r))
  have val (r:ℝ)(hr:r∈D) : X (p r)=X q+r • d+h r • m ∧ X (v r)=X q+r • d+j r • m:=
    ⟨(data r hr).2.2.2.2.1,(data r hr).2.2.2.2.2.1⟩
  have control (r:ℝ)(hr:r∈Icc lo hi):dist (X (p r)) (X q)≤W ∧ dist (X (v r)) (X q)≤W ∧
      dist (X (p r)) (X (v r))≤2*Real.pi*(σ*hi):=by
    have rd:=allIn hr
    have rp:=lp.trans_le (scale.trans hr.1)
    obtain ⟨hp,hv⟩:=val r rd
    obtain ⟨sep,hu,hj⟩:=the_primary_and_interleaving_actual_heights_are_close_and_uniformly_near_the_true_curvature_center lp (by linarith only [fits,lpL]) (by omega) sp P rd (scale.trans hr.1) angle
    have estimate(k:ℝ)(hk:|k|≤3*ℓ+σ*(2*Real.pi*(n:ℝ)*ℓ+r)):
        dist (X q+r • d+k • m) (X q)≤W:=by
      rw [dist_eq_norm,show X q+r • d+k • m-X q=r • d+k • m by abel]
      have triangle:=norm_add_le (r • d) (k • m)
      rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,du,mu,mul_one,mul_one,abs_of_pos rp] at triangle
      dsimp only [W]
      nlinarith only [triangle,hk,hr.2,mul_nonneg sp (sub_nonneg.mpr hr.2)]
    refine ⟨hp ▸ estimate _ hu,hv ▸ estimate _ hj,?_⟩
    rw [hp,hv,dist_eq_norm,show X q+r • d+h r • m-(X q+r • d+j r • m)=(h r-j r) • m by rw [sub_smul];abel,norm_smul,mu,mul_one,Real.norm_eq_abs]
    exact sep.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr.2 sp) (by positivity))
  have arc:=every_pair_of_genuine_oppositely_oriented_radial_material_sheets_has_linear_transverse_conjugate_flux_separation s normal law ap (X q) d m mu du orth p v h j (c:=1/2) span
    (fun r hr=>⟨(data r (allIn hr)).1,(data r (allIn hr)).2.1,(data r (allIn hr)).2.2.1,(data r (allIn hr)).2.2.2.1⟩)
    (fun r hr=>⟨outside _ (control r hr).1,outside _ (control r hr).2.1⟩)
    (fun r hr=>Filter.Eventually.mono (isOpen_Ioo.mem_nhds (allIn hr):∀ᶠ t in 𝓝 r,t∈D) (fun t ht=>val t ht))
    (fun r hr=>(data r (allIn hr)).2.2.2.2.2.2.2)
    (fun r hr=>(data r (allIn (Ioo_subset_Icc_self hr))).2.2.2.2.2.2.1)
  change (1/2:ℝ)*(hi-lo)≤|Δ hi-Δ lo| at arc
  have bn:‖B‖=1:=by
    have sq:=cross3_norm_sq m d
    change ‖B‖^2=‖m‖^2*‖d‖^2-inner ℝ m d^2 at sq
    rw [mu,du,real_inner_comm d m,orth] at sq
    nlinarith only [sq,norm_nonneg B]
  have td(r:ℝ):|Δ r|≤dist (Y (p r)) (Y (v r)):=by
    change |inner ℝ B _-inner ℝ B _|≤_
    rw [←inner_sub_right,dist_eq_norm]
    simpa only [bn,one_mul] using abs_real_inner_le_norm B (Y (p r)-Y (v r))
  have cases:(hi-lo)/4≤|Δ hi| ∨ (hi-lo)/4≤|Δ lo|:=by
    by_contra! hn
    have tr:=abs_sub (Δ hi) (Δ lo)
    linarith only [arc,tr,hn.1,hn.2]
  rcases cases with hhi|hlo
  · have c:=control hi (right_mem_Icc.mpr span.le)
    exact ⟨p hi,v hi,c.1,c.2.1,c.2.2,hhi.trans (td hi)⟩
  · have c:=control lo (left_mem_Icc.mpr span.le)
    exact ⟨p lo,v lo,c.1,c.2.1,c.2.2,hlo.trans (td lo)⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.genuine_interleaved_original_sheets_produce_spatially_close_points_with_uniformly_separated_true_end_conjugates


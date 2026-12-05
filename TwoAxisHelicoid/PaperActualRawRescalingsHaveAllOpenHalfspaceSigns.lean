import TwoAxisHelicoid.PaperSignedRescalingsControlAllNoncentralMaterialFibers
import TwoAxisHelicoid.PaperBlowdownUniformCollarLocalization
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Filter Topology Metric
open scoped Manifold ContDiff RealInnerProductSpace
/-- From the original no-fill two-axis surface one obtains genuine scales
at which every material label over the whole positive or negative open
halfspace has the required sign, including points of curvature blowup. -/
theorem no_fill_has_genuine_outer_rescalings_with_all_open_halfspace_material_signs
    (s:PaperSurface) {M:Set E3} (hs:s.image=M) {N:E3→E3} (normal:IsGeometricUnitNormalField M N)
    {S:ChartedSpace ℂ M} (hS:IsComplexStructureOf M N S)
    (no:letI:=S
      ¬∃T:ChartedSpace ℂ (OnePoint M),letI:=T
        IsManifold 𝓘(ℂ,ℂ) ω (OnePoint M) ∧ ContMDiff 𝓘(ℂ,ℂ) 𝓘(ℂ,ℂ) ω (OnePoint.some:M→OnePoint M))
    (horizontal:∀t:ℝ,(![t,0,0]:Fin 3→ℝ)∈range s.position)
    (vertical:∀t:ℝ,(![0,0,t]:Fin 3→ℝ)∈range s.position)
    (j:s.carrier≃ₜM)(jp:∀q,(j q:E3)=coordinateToEuclidean (s.position q))
    (d:OpenPartialHomeomorph M ℂ){r R:ℝ}(rp:0<r)(rr:r<R)
    (atlas:letI:=S;d∈IsManifold.maximalAtlas 𝓘(ℂ,ℂ) ω M)
    (core:IsCompact d.sourceᶜ)(target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R})
    (rad:Tendsto (fun x=>‖d x‖) (cocompact M) (𝓝 r))
    (cofinal:∀K:Set M,IsCompact K→∃t>r,∀z:ℂ,r<‖z‖→‖z‖<t→d.symm z∉K):
    ∃(m:E3)(g:RoundEndIdealCircle r→ℝ)(u v:RoundEndIdealCircle r),(m=e1 ∨ m=e3) ∧ Continuous g ∧ 0<g u ∧ g v<0 ∧
    ∃b:ℕ→ℝ,(∀i,0<b i) ∧ Tendsto b atTop (𝓝 0) ∧
      (∀n:ℕ,∀q:s.carrier,‖b n • coordinateToEuclidean (s.position q)‖≤(n:ℝ)+1 →
        (1/((n:ℝ)+1)≤ inner ℝ (b n • coordinateToEuclidean (s.position q)) m →
          -(1/((n:ℝ)+1))<g (roundMaterialDirection rp u (d (j q)))) ∧
        (inner ℝ (b n • coordinateToEuclidean (s.position q)) m≤ -(1/((n:ℝ)+1)) →
          g (roundMaterialDirection rp u (d (j q)))<1/((n:ℝ)+1))) ∧
      ∀(f:Filter ℕ),f.NeBot → f≤atTop → ∀(x:E3)(w:RoundEndIdealCircle r),
        (w:ℂ)∈materialLimitFiber f (fun i q=>b i • coordinateToEuclidean (s.position q)) (d ∘ j) x →
        (0< inner ℝ x m → 0≤g w) ∧ (inner ℝ x m<0 → g w≤0):=by
  obtain ⟨m,g,u,v,axis,ct,gu,gv,un,a,l,ap,sh,finer,separate⟩:=no_fill_has_true_rescalings_with_opposite_signed_unit_height_barriers
    s hs normal hS no horizontal vertical j jp d rp rr atlas core target rad cofinal
  let X:=coordinateToEuclidean ∘ s.position
  let Z:=fun i (q:s.carrier)=>a i • X q
  have endRad(δ:ℝ)(dp:0<δ):∀ᶠ i in (l:Filter ℕ),∀q:s.carrier,1≤‖Z i q‖ → r<‖d (j q)‖ ∧ ‖d (j q)‖<r+δ:=by
    have col:=blowdown_points_away_from_origin_in_collar d core target rad ap (sh.mono_left finer) zero_lt_one dp
    filter_upwards [col] with i good;intro q big
    exact (good (j q) (by rw [jp];exact big)).2
  have test:=unit_barriers_give_signed_tests_on_arbitrary_physical_balls (d ∘ j) Z rp u g ct m un l endRad separate
  obtain ⟨b,bp,shb,all⟩:=material_sign_tests_on_unit_barriers_have_uniform_outer_rescalings X
    (fun q=>g (roundMaterialDirection rp u (d (j q)))) m l finer a ap sh test
  refine ⟨m,g,u,v,axis,ct,gu,gv,b,bp,shb,all,?_⟩
  intro f ne fine x w hw
  let _:f.NeBot:=ne
  exact diagonal_signed_windows_control_all_limit_samples_on_both_open_halfspaces X (d ∘ j) rp u g ct m b all f fine hw
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.no_fill_has_genuine_outer_rescalings_with_all_open_halfspace_material_signs

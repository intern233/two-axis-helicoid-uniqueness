import TwoAxisHelicoid.PaperOpenOppositeSemicirclesSeparateStrip
import TwoAxisHelicoid.PaperBoundaryDiskSignInRealParameter
import TwoAxisHelicoid.PaperRoundEndLineSeparatesAngularWindows
import TwoAxisHelicoid.PaperWholeCollarMapsOutsideCompactConnector
import TwoAxisHelicoid.PaperJoinActualAxisTailsInsideRoundDisk
import TwoAxisHelicoid.PaperProperStripArcSeparatesVerticalWindows
noncomputable section
namespace TwoAxisHelicoid.Paper
open Complex Set Filter Topology Metric
open scoped Topology
def RoundEndSpecifiedWindows {M:Type*}[TopologicalSpace M] (d:OpenPartialHomeomorph M ℂ) (r:ℝ)
    (line:Set M)(u v:RoundEndIdealCircle r):Prop:=
  ∃U∈𝓝 (u:ℂ),∃V∈𝓝 (v:ℂ),∃t>r,∀W:Set M,IsPreconnected W → W⊆d.source →
    (∀p∈W,‖d p‖<t) → Disjoint W line → (∃p∈W,d p∈U) → ¬∃p∈W,d p∈V
/-- An axis separates prescribed endpoints interchanged by a genuine ideal
involution fixing both ends of that axis. -/
theorem material_line_separates_any_prescribed_opposite_windows
    {M:Type*}[TopologicalSpace M] (d:OpenPartialHomeomorph M ℂ) {r R:ℝ} (rp:0<r)
    (target:d.target={z:ℂ|r<‖z‖ ∧ ‖z‖<R}) (γ:ℝ→M) (cg:Continuous γ)
    (sl:∀ᶠ t in atBot,γ t∈d.source) (sr:∀ᶠ t in atTop,γ t∈d.source)
    (p q:RoundEndIdealCircle r) (pq:p≠q)
    (lp:Tendsto (d ∘ γ) atBot (𝓝 (p:ℂ))) (lq:Tendsto (d ∘ γ) atTop (𝓝 (q:ℂ)))
    (u v:RoundEndIdealCircle r)
    (sides: (0<(roundBoundaryTwoPointCoordinate p q u).im ∧ (roundBoundaryTwoPointCoordinate p q v).im<0) ∨
      (0<(roundBoundaryTwoPointCoordinate p q v).im ∧ (roundBoundaryTwoPointCoordinate p q u).im<0)):
    RoundEndSpecifiedWindows d r (range γ) u v:=by
  let f:=roundBoundaryTwoPointCoordinate (p:ℂ) (q:ℂ)
  have diff:(p:ℂ)≠(q:ℂ):=fun eq=>pq (Subtype.ext eq)
  have norm:‖(p:ℂ)‖=‖(q:ℂ)‖:=p.property.trans q.property.symm
  have qn:(q:ℂ)≠0:=norm_pos_iff.mp (rp.trans_eq q.property.symm)
  have atC(z:ℂ)(hz:‖(q:ℂ)‖≤‖z‖):ContinuousAt f z:=round_boundary_two_point_continuousAt qn diff norm hz
  have inner(y:M)(hy:y∈d.source):‖(q:ℂ)‖<‖d y‖:=by
    have inT:=d.map_source hy
    rw [target] at inT;exact q.property.trans_lt inT.1
  let h:=f ∘ (d ∘ γ)
  have ends:=round_boundary_two_point_endpoints qn diff
  have low:Tendsto h atBot (𝓝 (-1)):=by
    have e:f p= -1:=ends.1
    exact e ▸ (atC _ norm.ge).tendsto.comp lp
  have high:Tendsto h atTop (𝓝 1):=by
    have e:f q=1:=ends.2
    exact e ▸ (atC _ le_rfl).tendsto.comp lq
  obtain ⟨a,al⟩:=eventually_atBot.mp sl
  obtain ⟨b,br⟩:=eventually_atTop.mp sr
  let T:=max 1 (max (-a) b)
  have tp:0<T:=zero_lt_one.trans_le (le_max_left _ _)
  have left(x:ℝ)(le:x≤ -T):γ x∈d.source:=al x (by dsimp [T] at le;linarith [le_max_left (-a) b,le_max_right (1:ℝ) (max (-a) b)])
  have right(x:ℝ)(le:T≤x):γ x∈d.source:=br x ((le_max_right (-a) b).trans ((le_max_right _ _).trans le))
  have src(x:ℝ)(hx:x≤ -T ∨ T≤x):γ x∈d.source:=hx.elim (left x) (right x)
  have localH{K:Set ℝ}(sub:∀x∈K,γ x∈d.source):ContinuousOn h K:=by
    have cd:ContinuousOn (d ∘ γ) K:=d.continuousOn.comp cg.continuousOn sub
    exact fun x hx=>(atC _ (inner _ (sub x hx)).le).comp_continuousWithinAt (f:=d ∘ γ) (x:=x) (cd x hx)
  obtain ⟨F,cf,fl,fh,one,bound,bsmall,desc⟩:=join_two_actual_tails_by_interior_disk_chord h tp
    (localH left) (localH right) low high (fun x hx=>round_boundary_two_point_inside_disk diff norm (inner _ (src x hx)))
  have cu:=u.property.trans q.property.symm
  have cv:=v.property.trans q.property.symm
  have hu:‖f u‖=1:=round_boundary_two_point_on_circle qn diff norm cu.symm
  have hv:‖f v‖=1:=round_boundary_two_point_on_circle qn diff norm cv.symm
  have sep:∃U∈𝓝 (f u),∃V∈𝓝 (f v),∀K:Set ℂ,IsPreconnected K→(∀z∈K,-1<z.re ∧ z.re<1)→Disjoint K (range F)→
      (K∩U).Nonempty→¬(K∩V).Nonempty:=by
    rcases sides with ⟨up,vm⟩|⟨vp,um⟩
    · exact disk_arc_separates_any_two_opposite_semicircle_windows F cf fl fh one _ _ hu hv up vm
    · obtain ⟨V,vn,U,un,ap⟩:=disk_arc_separates_any_two_opposite_semicircle_windows F cf fl fh one _ _ hv hu vp um
      exact ⟨U,un,V,vn,fun K c h a x y=>ap K c h a y x⟩
  obtain ⟨U,un,V,vn,separate⟩:=sep
  obtain ⟨t,gt,cut⟩:=round_boundary_coordinate_uniform_outer_collar qn diff norm bsmall
  refine ⟨f ⁻¹' U,(atC _ cu.ge).tendsto un,f ⁻¹' V,(atC _ cv.ge).tendsto vn,t,q.property.symm.trans_lt gt,?_⟩
  intro W conn inside small avoid
  rintro ⟨x,xw,xu⟩ ⟨y,yw,yv⟩
  let K:=(f ∘ d) '' W
  have cont:ContinuousOn (f ∘ d) W:=fun z hz=>(atC _ (inner _ (inside hz)).le).comp_continuousWithinAt ((d.continuousOn.mono inside) z hz)
  have pre:IsPreconnected K:=conn.image _ cont
  have horiz:∀z∈K,-1<z.re ∧ z.re<1:=by
    rintro _ ⟨w,hw,rfl⟩
    exact abs_lt.mp ((f (d w)).abs_re_le_norm.trans_lt (round_boundary_two_point_inside_disk diff norm (inner _ (inside hw))))
  have dis:Disjoint K (range F):=by
    apply Set.disjoint_left.mpr
    rintro _ ⟨w,hw,rfl⟩ ⟨k,eq⟩
    rcases desc k with central|⟨z,sz,real⟩
    · have big:=cut _ (inner _ (inside hw)).le (small w hw)
      change F k=f (d w) at eq
      rw [eq] at central
      exact big.not_ge central
    · have eq':f (d (γ z))=f (d w):=real.symm.trans eq
      have pair:=round_boundary_two_point_injective qn diff norm (inner _ (src z sz)).le (inner _ (inside hw)).le eq'
      exact Set.disjoint_left.mp avoid hw ⟨z,d.injOn (src z sz) (inside hw) pair⟩
  exact separate K pre horiz dis ⟨_,mem_image_of_mem _ xw,xu⟩ ⟨_,mem_image_of_mem _ yw,yv⟩
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.material_line_separates_any_prescribed_opposite_windows

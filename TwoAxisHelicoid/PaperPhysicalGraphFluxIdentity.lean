import TwoAxisHelicoid.PaperLogGraphConormalAlgebra
import TwoAxisHelicoid.PaperPhysicalLogGraphFirstForm
import TwoAxisHelicoid.PaperEmbeddedDiskSmoothPhysicalLift

noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Filter Metric Topology Complex InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace

/-- Pointwise physical flux of any realized logarithmic minimal graph.
The signed Jacobian is calculated from the actual conformal disk and
the actual transition, with both conormal coordinates identified. -/
theorem realized_log_minimal_graph_flux_identity
    (m:E3)(unit:‖m‖=1)(Y Z:ℂ→E3)(G F:ℂ→ℂ)(φ:E3→ℝ)(R b:ℝ)(rp:0<R)
    (u:ℂ→ℝ){z:ℂ}(geo:∀w∈complexUnitDisk,HarmonicAt Z w ∧
      (inner ℝ (fderiv ℝ Z w 1) (fderiv ℝ Z w I)=0 ∧ ‖fderiv ℝ Z w 1‖=‖fderiv ℝ Z w I‖))
    (an:AnalyticOnNhd ℂ F complexUnitDisk)
    (rep:∀w∈complexUnitDisk,(F w).re=inner ℝ (Z w) m ∧ (F w).im=φ (Z w)+b)
    (maps:∀w,G w∈complexUnitDisk ∧ Z (G w)=Y w)(dG:DifferentiableAt ℝ G z)
    (du:DifferentiableAt ℝ u z)
    (graph:Y=ᶠ[𝓝 z] fun w=>((normalReferencePlaneCoordinates unit (Complex.exp w*(R:ℂ))):E3)+u w • m):
    let V:=fderiv ℝ G z
    let j:=‖fderiv ℝ Z (G z) 1‖^2*((V 1).re*(V I).im-(V 1).im*(V I).re)
    let S:=‖Complex.exp z*(R:ℂ)‖^2
    let W:=Real.sqrt (1+((fderiv ℝ u z 1)^2+(fderiv ℝ u z I)^2)/S)
    j≠0 ∧ |j|=S*W ∧
      j*fderiv ℝ (φ ∘ Y) z 1= -S*fderiv ℝ u z I ∧
      j*fderiv ℝ (φ ∘ Y) z I=S*fderiv ℝ u z 1:=by
  let w:=G z
  let V:=fderiv ℝ G z
  let B:=fderiv ℝ Z w
  let T:=innerSL ℝ m
  have act(y:E3):T y=inner ℝ y m:=by change inner ℝ m y=inner ℝ y m;exact real_inner_comm _ _
  have hw:w∈complexUnitDisk:=(maps z).1
  have hZ:HasFDerivAt Z B w:=((geo _ hw).1.1.differentiableAt (by simp)).hasFDerivAt
  have yz:Z ∘ G=Y:=funext fun s=>(maps s).2
  have first(v:ℂ):B (V v)=fderiv ℝ Y z v:=by
    rw [←yz,(hZ.comp z dG.hasFDerivAt).fderiv];rfl
  have eqF:(Complex.reCLM ∘ F)=ᶠ[𝓝 w] T ∘ Z:=by
    filter_upwards [isOpen_ball.mem_nhds hw] with x hx using (rep x hx).1.trans (act _).symm
  let H:=Complex.imCLM ∘ F
  have difH:DifferentiableAt ℝ H w:=Complex.imCLM.differentiableAt.comp _ ((an w hw).differentiableAt.restrictScalars ℝ)
  have app(v:ℂ):fderiv ℝ (φ ∘ Y) z v= -T (B (I*(V v))):=by
    have expr:φ ∘ Y=fun s=>(H ∘ G) s-b:=by
      funext s;change φ (Y s)=(F (G s)).im-b;rw [(rep _ (maps s).1).2,(maps s).2];ring
    rw [expr,((difH.hasFDerivAt.comp z dG.hasFDerivAt).sub_const b).fderiv]
    change fderiv ℝ (Complex.imCLM ∘ F) w (V v)=_
    rw [holomorphic_conjugate_real_derivative (an w hw).differentiableAt eqF,(T.hasFDerivAt.comp w hZ).fderiv]
    rfl
  let rr:=‖Complex.exp z*(R:ℂ)‖
  have p:0<rr:=norm_pos_iff.mpr (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr rp.ne'))
  obtain ⟨height,xx,yy,xy⟩:=physical_log_height_graph_first_form m unit Y u R du graph
  have ht(v:ℂ):T (B (V v))=fderiv ℝ u z v:=(act _).trans (first v ▸ height v)
  have alg:=conformal_log_graph_conormal_pair B T (V 1) (V I) (geo w hw).2.1 (geo w hw).2.2 p
    (by rw [ht,first];exact xx) (by rw [ht,first];exact yy) (by rw [ht,ht,first,first];exact xy)
  dsimp only at alg
  rw [ht 1,ht I,←app 1,←app I] at alg
  exact alg
end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.realized_log_minimal_graph_flux_identity

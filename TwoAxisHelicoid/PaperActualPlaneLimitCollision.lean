import TwoAxisHelicoid.PaperPlanarChartContainsSquare
import TwoAxisHelicoid.PaperRawPlanarSquareObstruction

set_option autoImplicit false
noncomputable section
namespace TwoAxisHelicoid.Paper
open Set Function Complex Filter Topology Metric Manifold InnerProductSpace
open scoped Topology ContDiff Manifold

/-- A regular local parametrization of the limiting plane through any point
of a nonconstant-height leaf forces actual intersections on the common filter.
The approximants need only be eventually continuous on each compact parameter set. -/
theorem BlowdownRegularAtlas.actual_surfaces_meet_local_planar_limit
    {s:PaperSurface} {a:ℕ→ℝ} {l:Ultrafilter ℕ} {S L:Set E3} (A:BlowdownRegularAtlas s a l S L)
    {x:E3} (reg:x∈L\S) (T:E3≃L[ℝ](Fin 3→ℝ))
    (varies:∃p q:IntrinsicBlowdownLeaf A x,T p.position 2≠T q.position 2)
    (y:IntrinsicBlowdownLeaf A x) {U:Set ℂ} (op:IsOpen U) {z:ℂ} (mem:z∈U)
    (Y:ℂ→E3) (sm:ContDiffOn ℝ 1 Y U) (im:Injective (fderiv ℝ Y z))
    (center:Y z=y.position) (plane:∀w∈U,T (Y w) 2=T y.position 2)
    (Y':ℕ→ℂ→E3) (regular:∀ K,IsCompact K→K⊆U→∀ᶠ j in (l:Filter ℕ),ContinuousOn (Y' j) K)
    (limit:TendstoLocallyUniformlyOn Y' Y (l:Filter ℕ) U):
    ∀ᶠ j in (l:Filter ℕ),∃ w∈U,∃q:s.carrier,Y' j w=a j • coordinateToEuclidean (s.position q):=by
  classical
  let Z:=T ∘ Y
  have smy:=sm.contDiffAt (op.mem_nhds mem)
  have sz:ContDiffAt ℝ 1 Z z:=T.contDiff.contDiffAt.comp z smy
  have der:fderiv ℝ Z z=T.toContinuousLinearMap.comp (fderiv ℝ Y z):=
    (T.toContinuousLinearMap.hasFDerivAt.comp z (smy.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have iz:Injective (fderiv ℝ Z z):=by rw [der];exact T.injective.comp im
  have flat:∀ᶠ w in 𝓝 z,Z w 2=Z z 2:=by
    filter_upwards [op.mem_nhds mem] with w wu using (plane w wu).trans (plane z mem).symm
  obtain ⟨r,rp,χ,kw,spec⟩:=planar_chart_contains_physical_square sz iz (op.mem_nhds mem) flat
  let D:C(unitInterval×unitInterval,E3):=⟨Y ∘ χ,sm.continuousOn.comp_continuous χ.continuous (fun p=>kw (mem_range_self p))⟩
  let K:=range χ
  have ck:IsCompact K:=isCompact_range χ.continuous
  have cont:∀ᶠ j in (l:Filter ℕ), Continuous (Y' j ∘ χ):=(regular K ck kw).mono
    fun j hj=>hj.comp_continuous χ.continuous (fun p=>mem_range_self p)
  let D':=fun j:ℕ=>if h:Continuous (Y' j ∘ χ) then (⟨Y' j ∘ χ,h⟩:C(unitInterval×unitInterval,E3)) else D
  have e:∀ᶠ j in (l:Filter ℕ),∀p,D' j p=Y' j (χ p):=cont.mono (fun j hj p=>by simp [D',hj])
  have uni: TendstoUniformlyOn Y' Y (l:Filter ℕ) K:=
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact ck).mp (limit.mono kw)
  have ud:TendstoUniformly (fun j p=>D' j p) D (l:Filter ℕ):=by
    rw [←tendstoUniformlyOn_univ]; apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε ep
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp uni ε ep,e] with j close de p _
    rw [de]
    exact close _ (mem_range_self p)
  have zc(i:Fin 3):Z z i=T y.position i:=congrArg (fun p:E3=>T p i) center
  have points(p:unitInterval×unitInterval):T (D p) 0=T y.position 0+(2*(p.1:ℝ)-1)*r ∧
      T (D p) 1=T y.position 1+(2*(p.2:ℝ)-1)*r ∧ T (D p) 2=T y.position 2:=by
    obtain ⟨u,v,w⟩:=spec p
    rw [zc] at u v w
    exact ⟨u,v,w⟩
  have left(v:unitInterval):T (D (0,v)) 0=T y.position 0-r:=by rw [(points (0,v)).1];norm_num;ring
  have right(v:unitInterval):T (D (1,v)) 0=T y.position 0+r:=by rw [(points (1,v)).1];norm_num
  have front(u:unitInterval):T (D (u,0)) 1=T y.position 1-r:=by rw [(points (u,0)).2.1];norm_num;ring
  have back(u:unitInterval):T (D (u,1)) 1=T y.position 1+r:=by rw [(points (u,1)).2.1];norm_num
  have hit:=A.raw_surfaces_meet_approximating_planar_square reg T varies y D rp left right front back (fun p=>(points p).2.2) D' ud
  filter_upwards [hit,e] with j hj eq
  obtain ⟨p,q,touch⟩:=hj
  exact ⟨χ p,kw (mem_range_self p),q,(eq p).symm.trans touch⟩

end TwoAxisHelicoid.Paper
#print axioms TwoAxisHelicoid.Paper.BlowdownRegularAtlas.actual_surfaces_meet_local_planar_limit

